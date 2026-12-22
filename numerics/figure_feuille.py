# -*- coding: utf-8 -*-
# CE QU'IL CALCULE : la figure de la Feuille, en francais et en anglais, en SVG et en PNG a 300 dpi, ecrite dans ../figures/.
# COMMANDE : python -I -X utf8 figure_feuille.py
# DUREE MESUREE : 4 s. A lancer depuis ce dossier ; chemins relatifs.
"""Figure : les frequences du pinceau, calculees a partir des seuls nombres premiers,
descendent sur les ordonnees des zeros de Riemann quand on raffine le pas h et qu'on
elargit la fenetre a.

Entree  : table1_omega.csv (meme dossier)
          colonnes a, h, k, omega_k, gamma_ceil, omega_minus_gamma, secteur
Sorties : figure_feuille_fr et _en, en .svg et en .png (300 dpi), ecrits dans ../figures/ si ce dossier
          existe a cote, sinon dans le dossier courant.

Aucune metadonnee n'est ecrite dans les fichiers produits (ni auteur, ni date, ni chemin).
Chemins relatifs seulement. Usage :  python -I -X utf8 figure_feuille.py
"""
import csv
import os
import re
from fractions import Fraction

import matplotlib
matplotlib.use("Agg")
# Graine fixe : sans elle, matplotlib donne aux marqueurs du SVG un identifiant tire au hasard
# a chaque execution, et deux SVG du meme trace different octet pour octet.
matplotlib.rcParams["svg.hashsalt"] = "feuille"
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D

CSV = "table1_omega.csv"
CSV_REPLI = CSV
# Les images vont dans figures/ du depot si ce dossier existe a cote, sinon ici meme.
DOSSIER_SORTIE = os.path.join("..", "figures") if os.path.isdir(os.path.join("..", "figures")) else "."

# Teintes sobres, une par ordonnee ; lisibles en noir et blanc par le marqueur.
TEINTES = ["#1f3b73", "#7b2d26", "#1d4f33"]
MARQUEURS = {"pair": "o", "impair": "s"}

TEXTES = {
    "fr": {
        "titre": "Les fréquences calculées à partir des seuls nombres premiers\ndescendent sur les zéros de Riemann",
        "y": "fréquence",
        "x": "fenêtre $a$ et pas $h$ du pinceau",
        "gamma": r"$\gamma_{%d}$",
        "leg_omega": r"$\omega_k$ : fréquences du pinceau (premiers seuls, aucun zéro en entrée)",
        "leg_gamma": r"$\gamma_k$ : ordonnées des zéros de $\zeta$",
        "leg_pair": "secteur pair",
        "leg_impair": "secteur impair",
        "note": "chaque ordonnée est approchée par deux fréquences, qui se resserrent sur elle",
    },
    "en": {
        "titre": "Frequencies computed from the primes alone\ndescend onto the Riemann zeros",
        "y": "frequency",
        "x": "window $a$ and step $h$ of the pencil",
        "gamma": r"$\gamma_{%d}$",
        "leg_omega": r"$\omega_k$: pencil frequencies (primes only, no zero as input)",
        "leg_gamma": r"$\gamma_k$: ordinates of the zeros of $\zeta$",
        "leg_pair": "even sector",
        "leg_impair": "odd sector",
        "note": "each ordinate is approached by two frequencies, which close in on it",
    },
}


def lire():
    chemin = CSV if os.path.exists(CSV) else CSV_REPLI
    with open(chemin, newline="", encoding="utf-8") as f:
        lignes = list(csv.DictReader(f))
    # Chaine emboitee : le pas h est divise par 2, puis la fenetre a double, puis h encore.
    # Ordre general : l'espace des fonctions-test croit, donc (a croissant, h decroissant).
    presentes = {(int(r["a"]), r["h"]) for r in lignes}
    config = sorted(presentes, key=lambda c: (c[0] * Fraction(1), -Fraction(c[1])))
    config.sort(key=lambda c: (Fraction(c[0]) / Fraction(c[1])))
    gammas = sorted({float(r["gamma_ceil"]) for r in lignes})
    return lignes, config, gammas


def tracer(langue, lignes, config, gammas):
    t = TEXTES[langue]
    fig, ax = plt.subplots(figsize=(7.2, 5.0))
    xs = list(range(1, len(config) + 1))

    # Les ordonnees des zeros : lignes horizontales fines.
    for i, g in enumerate(gammas):
        ax.axhline(g, color=TEINTES[i], lw=0.8, ls=(0, (6, 3)), alpha=0.75, zorder=1)
        ax.annotate(t["gamma"] % (i + 1) + f"\n{g:.4f}",
                    xy=(xs[-1] + 0.46, g), xycoords="data", ha="left", va="center",
                    fontsize=9, color=TEINTES[i], annotation_clip=False)

    # Les frequences du pinceau : une serie par ordonnee et par secteur.
    for i, g in enumerate(gammas):
        for secteur in ("pair", "impair"):
            ys = []
            for a, h in config:
                v = [float(r["omega_k"]) for r in lignes
                     if int(r["a"]) == a and r["h"] == h
                     and abs(float(r["gamma_ceil"]) - g) < 1e-9 and r["secteur"] == secteur]
                ys.append(v[0] if v else float("nan"))
            ax.plot(xs, ys, color=TEINTES[i], lw=1.1, alpha=0.9,
                    marker=MARQUEURS[secteur], ms=5.0, mfc="white", mew=1.1, zorder=3)

    ax.set_xticks(xs)
    ax.set_xticklabels([f"$a={a}$\n$h={h}$" for a, h in config], fontsize=9.5)
    ax.set_xlim(0.6, len(config) + 0.42)
    bas = min(gammas) - 0.9
    haut = max(float(r["omega_k"]) for r in lignes) + 0.9
    ax.set_ylim(bas, haut)
    ax.set_ylabel(t["y"], fontsize=10.5)
    ax.set_xlabel(t["x"], fontsize=10.5, labelpad=8)
    ax.set_title(t["titre"], fontsize=12.5, pad=12)
    ax.tick_params(axis="y", labelsize=9.5)
    for bord in ("top", "right"):
        ax.spines[bord].set_visible(False)
    ax.grid(axis="y", color="0.9", lw=0.6, zorder=0)
    ax.set_axisbelow(True)

    poignees = [
        Line2D([], [], color="0.25", lw=1.1, marker="o", ms=5, mfc="white", mew=1.1,
               label=t["leg_omega"]),
        Line2D([], [], color="0.25", lw=0.8, ls=(0, (6, 3)), label=t["leg_gamma"]),
        Line2D([], [], color="0.25", lw=0, marker="o", ms=5, mfc="white", mew=1.1,
               label=t["leg_pair"]),
        Line2D([], [], color="0.25", lw=0, marker="s", ms=5, mfc="white", mew=1.1,
               label=t["leg_impair"]),
    ]
    # La legende se place dans la bande libre entre deux groupes de frequences.
    ax.legend(handles=poignees, loc="center left", bbox_to_anchor=(0.005, 0.30),
              fontsize=8.8, frameon=False, handlelength=2.4, labelspacing=0.55)
    fig.text(0.5, 0.015, t["note"], ha="center", fontsize=8.6, color="0.35")
    fig.tight_layout(rect=(0, 0.035, 1, 1))
    return fig


def enregistrer(fig, base):
    fig.savefig(base + ".svg", format="svg", metadata={"Creator": None, "Date": None})
    fig.savefig(base + ".png", format="png", dpi=300, metadata={"Software": None})
    # Le SVG porte un commentaire et un bloc de metadonnees de l'outil de trace : on les retire.
    with open(base + ".svg", encoding="utf-8") as f:
        svg = f.read()
    svg = re.sub(r"<!--.*?-->\n?", "", svg, flags=re.S)
    svg = re.sub(r"[ \t]*<metadata>.*?</metadata>\n?", "", svg, flags=re.S)
    # Identifiants internes nommes d'apres l'outil de trace : on les neutralise.
    svg = svg.replace("matplotlib.axis_", "axe_")
    with open(base + ".svg", "w", encoding="utf-8") as f:
        f.write(svg)


def main():
    lignes, config, gammas = lire()
    print(f"configurations : {config}")
    print(f"ordonnees : {[round(g, 6) for g in gammas]}")
    for langue in ("fr", "en"):
        fig = tracer(langue, lignes, config, gammas)
        base = os.path.join(DOSSIER_SORTIE, f"figure_feuille_{langue}")
        enregistrer(fig, base)
        plt.close(fig)
        for ext in (".svg", ".png"):
            print(f"  ecrit {base}{ext}  ({os.path.getsize(base + ext)} octets)")


if __name__ == "__main__":
    main()
