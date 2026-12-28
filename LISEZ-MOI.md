# Un pinceau de Hilbert–Pólya construit à partir des seuls nombres premiers, et pourquoi seuls les premiers le portent

*Théorème. Sans l'hypothèse de Riemann, Λ est le seul poids qui garde positive la forme de Weil : aucune autre suite que les nombres premiers ne peut porter cet opérateur.*

$$\int_{\mathbb R}\Xi(\xi)^2\,\mathcal P_R(\xi)\,d\mu_c(\xi) \;=\; \underbrace{W_\Lambda(Y_R)}_{=\,0} \;+\; 2\sum_{n\ge2}\bigl(\Lambda(n)-c(n)\bigr)\,n^{-1/2}\underbrace{\int_{-\pi/6}^{\pi/6}\mathrm{Re}\,R(\log n+i\theta)\,p_R(\theta)\,d\theta}_{=\,0\ \text{pour tout}\ n\,\ge\,2}$$

**Statut.** La dernière condition, la positivité de la densité $p_R$, est démontrée avec l'aide de l'ordinateur, par un certificat en arithmétique d'intervalles ([`theorem/certificates/`](theorem/certificates/)).

**Selunah** · *[Read in English](README.md)* · Le texte : [`ANULIOS_FR.pdf`](ANULIOS_FR.pdf) (anglais : [`ANULIOS_EN.pdf`](ANULIOS_EN.pdf))

**Mots-clés :** fonction zêta de Riemann · zéros de zêta · opérateur de Hilbert–Pólya · nombres premiers · formule explicite de Weil · positivité de Weil · poids admissibles · fonction thêta · formes modulaires · opérateurs de Fredholm · arithmétique d'intervalles · Lean 4 · vérification formelle

**Recherché aussi comme :** opérateur de Hilbert–Pólya explicite · opérateur auto-adjoint des zéros de la fonction zêta · interprétation spectrale des zéros de Riemann · opérateur construit à partir des nombres premiers · opérateur positif et hypothèse de Riemann · espace de de Branges · représentation spectrale de Krein · approche spectrale de l'hypothèse de Riemann · critère de positivité de Weil · preuve assistée par ordinateur

---

## Ce que dit l'identité

- **À gauche, les zéros de $\zeta$ ; à droite, les premiers.**
- **Les poids admissibles.** Mettez une suite réelle $c = (c(n))_{n\ge2}$ à la place de la fonction de von Mangoldt $\Lambda$ dans la formule explicite de Weil. Disons-la *admissible* si la forme quadratique reste positive. Elle porte alors une mesure positive $\mu_c$ sur la droite réelle.
- **Le témoin.** Le témoin $Y_R$ est un témoin thêta, décalé dans le plan complexe et moyenné par une densité $p_R$. Il tue les deux termes de droite sans hypothèse de Riemann.
  - Le premier s'annule parce que le spectre du témoin est un multiple de $\Xi^2$, nul en chaque zéro de $\zeta$, où qu'il soit.
  - Le second s'annule terme à terme, parce que $p_R$ est aveugle à tous les entiers $n \ge 2$.
- **La conclusion.** Comme $\mathcal P_R \ge 1$, la mesure $\mu_c$ ne peut vivre que là où $\Xi$ s'annule.

## Les résultats

> **Théorème A.** Pour tout poids admissible $c$, la mesure $\mu_c$ vit sur les zéros réels de $\Xi$. *Sans hypothèse de Riemann.*
>
> **Corollaire.** $\Lambda$ est le seul poids admissible possible : $\mathcal C_\infty \subset \{\Lambda\}$, sans aucune hypothèse de croissance sur $c$.

- **Avec l'hypothèse de Riemann**, résultat connu (référence [Alp] du texte), on obtient $\mathcal C_\infty = \{\Lambda\}$ : seuls les premiers portent l'opérateur d'Anulios. C'est **la Conjecture d'Anulios du texte de décembre, désormais démontrée** ; sa seule entrée numérique, la positivité de $p_R$, est certifiée en arithmétique d'intervalles.
- **Sans hypothèse de Riemann**, il existe au plus un poids admissible, et $\mathrm{RH} \iff \Lambda \in \mathcal C_\infty \iff \mathcal C_\infty \neq \emptyset \iff \mathcal C_t \neq \emptyset$ pour toute fenêtre finie $t$.
- **Théorème B (rigidité signée).** Un poids admissible qui domine $\Lambda$, ou qui est dominé par lui, est $\Lambda$. Démontré sans hypothèse de Riemann et sans hypothèse de croissance.

**L'opérateur.** Avec les nombres premiers, sans qu'aucun zéro de $\zeta$ n'entre dans la construction, le texte bâtit des problèmes aux valeurs propres généralisés de taille finie, $A\,v = \omega^2 M\,v$ (le *pinceau*), dont les fréquences descendent sur les ordonnées des zéros. Avec des splines cubiques et les premiers jusqu'à $53$, la première fréquence est à $1{,}7\cdot10^{-6}$ au-dessus de $\gamma_1$ (mesuré).

**Pourquoi la densité existe : l'équation est modulaire.** Avec $\tau = ie^{i\theta}$, l'arc $[-\pi/6, \pi/6]$ est l'arc du bas du domaine fondamental de $SL_2(\mathbb Z)$, et $\int_\rho^{\rho+1} e^{2i\pi n\tau}E_4^{3/2}/\Delta\,d\tau = \delta_{n,1}$. La densité modèle $2\pi\sqrt{j}/|\eta|^{12}$ est donc aveugle à tous les $n \ge 2$. La vraie densité $p_R$ est ce modèle, déformé par l'arithmétique, et un argument de Fredholm démontre qu'elle existe, sans hypothèse de Riemann.

## Théorème A+ (28 décembre 2026) : l'opérateur de Hilbert–Pólya porté par les nombres premiers, explicitement

*Sans l'hypothèse de Riemann, cet opérateur explicite n'est positif sur chaque fenêtre que pour $c=\Lambda$ : seuls les nombres premiers le portent.* La note : [`THEOREME_A_PLUS_FR.pdf`](THEOREME_A_PLUS_FR.pdf) (anglais : [`THEOREM_A_PLUS_EN.pdf`](THEOREM_A_PLUS_EN.pdf)).

Sur $L^2_{\mathrm{pair}}(-t,t)$, pour une suite réelle $c=(c(n))_{n\ge2}$ :

$$H_t(c)=P_t\Big[\,a(D)+2\,|\mathrm{ch}\rangle\langle\mathrm{ch}|-\sum_{2\le n<e^{2t}}\frac{c(n)}{\sqrt n}\,\big(\tau_{\log n}+\tau_{-\log n}\big)\Big]P_t$$

$$a(\xi)=\mathrm{Re}\,\psi\big(\tfrac14+\tfrac{i\xi}{2}\big)-\log\pi,\qquad \mathrm{ch}(x)=\cosh\tfrac{x}{2},\qquad (\tau_s f)(x)=f(x-s)$$

$$\langle f,a(D)f\rangle=c_0\|f\|^2+\int_0^\infty\frac{2e^{-x/2}}{1-e^{-2x}}\big(\|f\|^2-\langle f,\tau_x f\rangle\big)\,dx,\qquad c_0=\psi(\tfrac14)-\log\pi$$

- **Théorème A+.** Si $H_t(c)\succeq 0$ pour tout $t>0$, alors $c=\Lambda$.
  - Il vaut sans RH. Il est assisté par ordinateur, avec la même unique dépendance que le Théorème A.
  - La déduction finale est certifiée en Lean ([`lean/KHS/Note/TheoremAPlus.lean`](lean/KHS/Note/TheoremAPlus.lean)).
- **Corollaire.** Les trois énoncés suivants sont équivalents :
  - RH est vraie ;
  - $H_t(\Lambda)\succeq 0$ pour tout $t$ ;
  - sur chaque fenêtre, il existe une suite $c_t$ qui rend $H_t(c_t)$ positif.
- **Le pont que nous construisons (ouvert).** Sur chaque fenêtre finie, trouver une suite $c_t$, n'importe laquelle, dont l'opérateur $H_t(c_t)$ est positif : d'abord le cœur sans le pôle, puis le pôle. Le Théorème A+ force alors $c_t\to\Lambda$, et RH s'ensuivrait de ce côté seul.

## Comment chaque énoncé est établi

Chaque énoncé porte son statut : certifié en Lean 4, démontré sur papier, démontré avec l'aide de l'ordinateur, mesuré, conjecture, en cours, ou résultat connu. Un résultat mesuré n'est jamais présenté comme démontré.

- **Lean 4 :**
  - le pinceau et le Théorème d'Anulios (sous RH) ;
  - l'équivalence de plusieurs critères de positivité avec RH ;
  - la déduction du Théorème B ;
  - la déduction finale du Théorème A, sous hypothèses nommées ([`lean/KHS/Note/TheoremA.lean`](lean/KHS/Note/TheoremA.lean)).
- **Sur papier, sans RH :**
  - les fondations ;
  - les témoins décalés ;
  - le modèle modulaire ;
  - l'existence de $p_R$ ;
  - le Théorème B ;
  - le Théorème A, à la positivité de $p_R$ près ;
  - le Corollaire.
- **Arithmétique d'intervalles :**
  - plusieurs régions de positivité, sans RH ;
  - le sens « dominé » du Théorème B ;
  - la positivité de $p_R$ : $E \le 0{,}6208 < 0{,}9460$, marge $0{,}325$ ([`theorem/certificates/`](theorem/certificates/)).
- **Mesuré :** le facteur de déformation $p_R/p_{\mathrm{mod}}$ reste entre $0{,}87$ et $1{,}28$ sur tout l'arc, par trois méthodes indépendantes.

## Ce qui reste ouvert

La positivité lue par l'équation de la chaleur : démontrée sans RH jusqu'à $\beta = 2$ pour les premiers $\{2,3\}$, par arithmétique d'intervalles ; aller jusqu'à $\beta \to 0$ demandera un argument, pas seulement du calcul.

## Comment vérifier

```
python verify.py
```

- La commande reconstruit le projet Lean, affiche les axiomes de chaque déclaration certifiée et les empreintes des fichiers scellés, et conclut par `ALL_CLAIMS_VERIFIED`.
- Aucune déclaration certifiée ne contient de `sorry` ; toutes n'utilisent que `propext`, `Classical.choice` et `Quot.sound`.
- Les énoncés certifiés sont listés dans [`CLAIMS.md`](CLAIMS.md).
- **Pour reproduire le certificat de $p_R$,** suivez le README de chaque dossier : [`theorem/certificates/core/`](theorem/certificates/core/) (le cœur de la densité) et [`theorem/certificates/operator_tail/`](theorem/certificates/operator_tail/) (la queue de l'opérateur).
- Les sources du texte sont dans [`theorem/sources/`](theorem/sources/).

## Les fondations

Le travail de décembre est conservé tel qu'il a été publié, dans [`anteriority/`](anteriority/) ; ses dates sont dans l'historique du dépôt :

- [`anteriority/ARTICLE_FR.pdf`](anteriority/ARTICLE_FR.pdf) (anglais : [`anteriority/ARTICLE_EN.pdf`](anteriority/ARTICLE_EN.pdf)) : *Faire sonner les nombres premiers*, le texte de décembre, dont le texte ci-dessus est la version enrichie.
- [`anteriority/NOTE_2026-12-26_FR.md`](anteriority/NOTE_2026-12-26_FR.md) (anglais : [`anteriority/NOTE_2026-12-26_EN.md`](anteriority/NOTE_2026-12-26_EN.md)) : les résultats du 26 décembre.
- [`CLAIMS.md`](CLAIMS.md) et [`claims.json`](claims.json) : chaque énoncé certifié.
- [`proofs/`](proofs/) : les preuves écrites.
- [`numerics/`](numerics/) : les calculs et les certificats d'intervalles, chacun avec sa sortie prédite et sa sortie enregistrée.
- [`lean/`](lean/) : le projet Lean 4.

## Antériorités

Les antériorités sont discutées dans le texte. En particulier, M. Suzuki a étudié la forme quadratique de Weil par une autre voie (arXiv:2606.09096, arXiv:2610.32704), et démontré, sous RH, la borne et la convergence du pinceau au continu. Les résultats présentés ici ont été obtenus sans s'appuyer sur ces travaux.

## Comment ce travail a été fait

Selunah est le créateur de ce travail, au sens premier du mot. L'idée de départ, la vision d'ensemble du système à toutes ses échelles, les images qui ont orienté la recherche, les questions et chaque décision passent par lui. L'intelligence artificielle a donné corps à cette pensée : elle a produit les mathématiques, les démonstrations, les calculs, le code Lean et la rédaction, sous la direction de Selunah. Sans elle, cette rigueur serait hors de portée. Sans lui, il n'y aurait rien eu à rendre rigoureux.

Le jugement n'appartient ni à l'un ni à l'autre. Selunah ne prétend pas valider seul chaque ligne : les énoncés marqués certifiés sont vérifiés par Lean, qui ne croit personne sur parole, et chacun peut le refaire avec `python verify.py`. Tous les autres portent leur statut, écrit à côté de chacun.

---

*Les nombres premiers ne sont pas une liste. On peut les faire sonner — et ce qu'on entend, ce sont les zéros.*
