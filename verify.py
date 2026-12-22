#!/usr/bin/env python3
"""Check the Lean claims of this repository.

Steps:
  1. `lake build` in lean/  (skipped with --skip-build).
  2. Source scan of lean/KHS: no `sorry`, no `admit`, no `axiom` declaration (comments and strings ignored).
  3. `#print axioms` for every Lean declaration listed in claims.json, compared with the expected list.
  4. Each Lean statement copied in claims.json occurs verbatim (up to whitespace) in its source file.
  5. SHA-256 of every file listed in claims.json.
  6. Every file named in a "proof" field of claims.json exists (existence only: proofs and scripts are not sealed).

Prints a table and `ALL_CLAIMS_VERIFIED = True` or `False`. Exit code 0 if True, 1 otherwise.
No network access. The only file written is lean/.lake/verify/VerifyClaims.lean (inside the build directory);
`lake build` itself writes only inside lean/.lake.
Prerequisite (network, done once, outside this script): `cd lean && lake exe cache get`.
"""
import argparse, hashlib, json, os, re, shutil, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))


def strip_comments_and_strings(src):
    """Remove Lean comments (nested /- -/, line --) and string literals."""
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth > 0:
            if src.startswith("/-", i):
                depth += 1; i += 2
            elif src.startswith("-/", i):
                depth -= 1; i += 2
            else:
                i += 1
            continue
        if src.startswith("/-", i):
            depth = 1; i += 2
        elif src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
        elif src[i] == '"':
            i += 1
            while i < n and src[i] != '"':
                i += 2 if src[i] == "\\" else 1
            i += 1
        else:
            out.append(src[i]); i += 1
    return "".join(out)


def scan_sources(lean_dir):
    bad = []
    root = os.path.join(lean_dir, "KHS")
    for dp, dn, fn in os.walk(root):
        for f in fn:
            if not f.endswith(".lean"):
                continue
            p = os.path.join(dp, f)
            code = strip_comments_and_strings(open(p, encoding="utf-8").read())
            for tok, pat in (("sorry", r"\bsorry\b"), ("admit", r"\badmit\b"),
                             ("axiom", r"^\s*(?:private\s+|protected\s+)?axiom\s")):
                for m in re.finditer(pat, code, re.M):
                    bad.append((os.path.relpath(p, lean_dir).replace(os.sep, "/"), tok))
    return bad


def norm(s):
    return " ".join(s.split())


def heads(stmt, name, keywords):
    """True iff the quoted text starts with `<keyword> <name>` followed by a separator."""
    t = norm(stmt)
    return any(re.match(re.escape(k) + r"\s+" + re.escape(name) + r"(?=[\s:({\[]|$)", t) for k in keywords)


def sha256(p):
    h = hashlib.sha256()
    with open(p, "rb") as fh:
        for b in iter(lambda: fh.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def lean_decls(claims):
    return [(c["id"], d) for c in claims["claims"] for d in c.get("lean", [])]


def run_axioms(lean_dir, claims, runner, work_dir):
    decls = lean_decls(claims)
    mods = sorted({d["file"][:-len(".lean")].replace("/", ".") for _, d in decls})
    os.makedirs(work_dir, exist_ok=True)
    path = os.path.join(work_dir, "VerifyClaims.lean")
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write("".join("import %s\n" % m for m in mods) + "\n")
        fh.write("".join("#print axioms %s\n" % d["full_name"] for _, d in decls))
    r = subprocess.run(runner + [path], cwd=lean_dir, capture_output=True)
    out = (r.stdout + r.stderr).decode("utf-8", errors="replace")
    found = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out):
        found[m.group(1)] = sorted(a.strip() for a in m.group(2).split(",") if a.strip())
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", out):
        found[m.group(1)] = []
    return found, out, r.returncode


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--lean-dir", default=os.path.join(HERE, "lean"))
    ap.add_argument("--claims", default=os.path.join(HERE, "claims.json"))
    ap.add_argument("--skip-build", action="store_true", help="assume `lake build` was already run")
    ap.add_argument("--threads", type=int, default=0,
                    help="set LEAN_NUM_THREADS for `lake build` (fewer parallel jobs; useful on machines with little memory)")
    a = ap.parse_args()
    lean_dir = os.path.abspath(a.lean_dir)
    claims = json.load(open(a.claims, encoding="utf-8"))
    expected = sorted(claims.get("expected_axioms_default", ["propext", "Classical.choice", "Quot.sound"]))
    ok = True
    lake = shutil.which("lake")
    if lake is None:
        print("ERROR: `lake` not found on PATH (install elan: the toolchain is pinned in lean/lean-toolchain).")
        print("ALL_CLAIMS_VERIFIED = False")
        return 1
    if not os.path.isdir(os.path.join(lean_dir, ".lake", "packages", "mathlib")):
        print("ERROR: Mathlib is not present in lean/.lake/packages. Run once (network): cd lean && lake exe cache get")
        print("ALL_CLAIMS_VERIFIED = False")
        return 1

    # 1. build
    if a.skip_build:
        print("[1] lake build: skipped (--skip-build)")
    else:
        env = dict(os.environ)
        if a.threads > 0:
            env["LEAN_NUM_THREADS"] = str(a.threads)
        r = subprocess.run([lake, "build"], cwd=lean_dir, capture_output=True, env=env)
        out = (r.stdout + r.stderr).decode("utf-8", errors="replace")
        n_sorry = len(re.findall(r"declaration uses 'sorry'", out))
        print("[1] lake build: exit %d, 'declaration uses sorry' warnings: %d" % (r.returncode, n_sorry))
        if r.returncode != 0 or n_sorry:
            ok = False
            errs = [l for l in out.splitlines() if "error" in l or "declaration uses 'sorry'" in l]
            print("\n".join(errs[:60]))
            print(out[-2000:])

    # 2. sources
    bad = scan_sources(lean_dir)
    print("[2] source scan of lean/KHS (sorry / admit / axiom): %d occurrence(s)" % len(bad))
    for f, t in bad:
        print("    %s: %s" % (f, t))
    if bad:
        ok = False

    # 3. axioms
    found, out, rc = run_axioms(lean_dir, claims, [lake, "env", "lean"], os.path.join(lean_dir, ".lake", "verify"))
    if rc != 0:
        ok = False
        print("[3] `lake env lean` exited with code %d:" % rc)
        print(out[-4000:])

    # 4. statements, 5. hashes
    texts, hashes = {}, {}
    for f, h in claims.get("files_sha256", {}).items():
        p = os.path.join(lean_dir, f)
        if os.path.isfile(p):
            texts[f] = open(p, encoding="utf-8").read()
            hashes[f] = sha256(p)

    rows = []
    by_id = {c["id"]: c for c in claims["claims"]}
    for cid, d in lean_decls(claims):
        exp = sorted(by_id[cid].get("expected_axioms", expected))
        if exp != expected:
            print("    WARNING: %s overrides the expected axioms: %s" % (cid, exp))
        got = found.get(d["full_name"])
        ax_ok = got is not None and got == exp and "sorryAx" not in got
        # the quoted statement must be the declaration of THIS name, and must occur verbatim in the file
        named = (heads(d["lean_statement"], d["name"], ("theorem", "lemma"))
                 and (d["full_name"] == d["name"] or d["full_name"].endswith("." + d["name"])))
        st_ok = named and d["file"] in texts and norm(d["lean_statement"]) in norm(texts[d["file"]])
        sh_ok = hashes.get(d["file"]) == d["sha256"] == claims["files_sha256"].get(d["file"])
        rows.append((cid, d["full_name"], ax_ok, st_ok, sh_ok, got))
        ok = ok and ax_ok and st_ok and sh_ok
    for h in claims.get("hypotheses", []):
        if "sha256" not in h:
            continue
        st_ok = heads(h["lean_definition"], h["name"], ("def", "abbrev")) and h["file"] in texts and \
            norm(h["lean_definition"]) in norm(texts[h["file"]]) and all(
            norm(e) in norm(texts[h["file"]]) for e in h.get("extra_definitions", []))
        sh_ok = hashes.get(h["file"]) == h["sha256"]
        rows.append((h["id"], h["full_name"], None, st_ok, sh_ok, None))
        ok = ok and st_ok and sh_ok
    for f, h in claims.get("files_sha256", {}).items():
        if hashes.get(f) != h:
            ok = False

    print("[3-5] per declaration (axioms / statement verbatim / file SHA-256):")
    w = max(len(r[1]) for r in rows)
    print("    %-12s %-*s  %-6s %-9s %-6s" % ("id", w, "declaration", "axioms", "statement", "sha256"))
    yn = lambda v: "-" if v is None else ("OK" if v else "FAIL")
    for cid, name, ax, st, sh, got in rows:
        print("    %-12s %-*s  %-6s %-9s %-6s" % (cid, w, name, yn(ax), yn(st), yn(sh)))
        if ax is False:
            exp = sorted(by_id[cid].get("expected_axioms", expected))
            print("        axioms found: %s ; expected: %s" % (got, exp))
    print("    files listed: %d, SHA-256 matching: %d" % (len(claims.get("files_sha256", {})),
          sum(1 for f, h in claims.get("files_sha256", {}).items() if hashes.get(f) == h)))
    root = os.path.dirname(os.path.abspath(a.claims))
    missing = [(c["id"], f) for c in claims["claims"] for f in c.get("proof", [])
               if not os.path.exists(os.path.join(root, f))]
    print("[6] files named in 'proof' fields: %d, missing: %d" % (
        sum(len(c.get("proof", [])) for c in claims["claims"]), len(missing)))
    for cid, f in missing:
        print("    %s: %s not found" % (cid, f))
    if missing:
        ok = False
    print("ALL_CLAIMS_VERIFIED = %s" % ok)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
