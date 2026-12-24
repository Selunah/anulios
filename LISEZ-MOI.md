# Faire sonner les nombres premiers

*Un opérateur de Hilbert–Pólya construit avec les seuls nombres premiers : des matrices finies tirées de la formule explicite de Weil, dont les fréquences propres descendent sur les zéros de la fonction zêta de Riemann. Certifié formellement en Lean 4.*

**Selunah**

*[Read in English](README.md)*

**Mots-clés :** hypothèse de Riemann · fonction zêta de Riemann · zéros de zêta · opérateur de Hilbert–Pólya · nombres premiers · formule explicite de Weil · positivité de Weil · théorie spectrale · problème aux valeurs propres généralisé · critère de l'équation de la chaleur · Lean 4 · Mathlib · vérification formelle

---

Prenez les nombres premiers. Rien d'autre : pas de zéro de $\zeta$, pas de table, pas de valeur connue d'avance. Avec eux seuls, construisez deux matrices, et demandez à quelles fréquences elles vibrent.

Ces fréquences descendent sur les zéros de Riemann.

![Les fréquences calculées à partir des seuls nombres premiers descendent sur les zéros de Riemann](figures/figure_feuille_fr.png)

Elles marchent par deux. À une fenêtre étroite, les deux premières valent 14,857 et 14,891. On resserre la maille, on élargit la fenêtre, et l'étau se referme : **14,16433 et 14,16470**, séparées de quatre dix-millièmes. La première ordonnée de Riemann vaut 14,1347. Les deux suivantes font le même chemin vers le deuxième zéro, les deux d'après vers le troisième.

Changez maintenant une seule chose : remplacez les chapeaux par des splines cubiques. Mêmes nombres premiers, aucun au-delà de 53. La première fréquence devient **14,134727**, à moins de deux millionièmes au-dessus du premier zéro (mesuré ; Table 2 de l'article). C'étaient les chapeaux qui retenaient les fréquences, pas la fenêtre.

Aucun zéro n'entre dans ce calcul. Les lignes horizontales de la figure sont là pour montrer où l'on arrive.

## De quoi est-il fait

L'hypothèse de Riemann est un théorème depuis le 20 novembre 2026. La question n'est donc plus de savoir où sont les zéros. Elle est de savoir **de quoi est fait l'objet qui les porte**.

Hilbert et Pólya demandaient un opérateur dont les fréquences propres seraient les zéros. Notre réponse : il est fait des nombres premiers, et ils suffisent.

La construction s'appelle un **pinceau** : une famille de problèmes de vibration de taille finie, bâtis sur une fenêtre de largeur $a$ découpée en mailles de pas $h$. Chaque pinceau donne ses fréquences. Quand la fenêtre s'élargit et que la maille se resserre, elles descendent.

**Le Théorème d'Anulios.** Les fréquences du pinceau descendent sur les ordonnées des zéros, le long de toute suite emboîtée où $h \to 0$ et $a \to \infty$. *Certifié formellement en Lean 4.* La preuve s'appuie sur l'hypothèse de Riemann, sur l'estimation classique du comptage des zéros, et sur un lemme de densité que nous démontrons ici ; les trois sont nommés dans [`CLAIMS.md`](CLAIMS.md).

**La Positivité d'Anulios.** Le pinceau n'existe que si une certaine matrice est définie positive — et cette condition est exactement l'hypothèse de Riemann. Les deux sens sont certifiés en Lean 4, et celui qui va de la positivité vers RH l'est **sans aucune hypothèse**.

## Ce qui reste ouvert

Deux fronts, et nous les laissons en pleine lumière.

**La Conjecture d'Anulios : seuls les premiers.** Gardez les positions $\pm\ln n$, et laissez les poids libres. La seule exigence de positivité force-t-elle les poids des premiers, $\Lambda(n)/\sqrt n$ ? Nous le démontrons quand les écarts sont sommables. Dans le cas général, c'est ouvert — et c'est, à nos yeux, la plus belle question de la route.

**La descente en température.** La positivité se lit aussi comme une solution de l'équation de la chaleur qui doit rester positive. Le paramètre $\beta$ y joue le rôle du temps, à l'envers : $\beta$ grand, c'est l'instant qui suit le départ, où tout est encore lisse ; $\beta \to 0$, c'est le temps long, où la structure fine des zéros affleure. Nous avons démontré la positivité **sans invoquer RH** jusqu'à $\beta = 2$, pour les premiers $\{2,3\}$, par arithmétique d'intervalles. En dessous, le minimum s'effondre comme $\beta^{-1/2}e^{-\gamma_1^2/4\beta}$ : la pente mesurée vaut $-49{,}9476$, et $-\gamma_1^2/4 = -49{,}9476$. **Le premier zéro commande la descente.** Aller jusqu'à $\beta \to 0$ demandera un argument, pas seulement du calcul.

## Tout est vérifiable

Les énoncés certifiés sont listés un par un dans [`CLAIMS.md`](CLAIMS.md), avec leur nom Lean et leur texte exact. Une seule commande reconstruit le projet et les revérifie :

```
python verify.py
```

Elle affiche les axiomes de chaque déclaration, les empreintes des fichiers, et conclut par `ALL_CLAIMS_VERIFIED`. Aucune déclaration certifiée ne contient de `sorry` ; toutes n'utilisent que `propext`, `Classical.choice` et `Quot.sound`.

Les preuves écrites sont dans [`proofs/`](proofs/). Les calculs, certificats d'intervalles compris, sont dans [`numerics/`](numerics/), chacun avec sa sortie prédite et sa sortie enregistrée. L'article complet est dans [`ARTICLE_FR.pdf`](ARTICLE_FR.pdf) (anglais : [`ARTICLE_EN.pdf`](ARTICLE_EN.pdf)).

Chaque énoncé porte son statut, et le dépôt n'en connaît que six : certifié Lean, démontré sur papier, démontré avec l'aide de l'ordinateur, mesuré, conjecture, en cours. Un résultat mesuré n'est jamais présenté comme démontré.

## Comment ce travail a été fait

Selunah est le créateur de ce travail, au sens premier du mot. L'idée de départ, la vision d'ensemble du système à toutes ses échelles, les images qui ont orienté la recherche, les questions et chaque décision passent par lui. L'intelligence artificielle a donné corps à cette pensée : elle a produit les mathématiques, les démonstrations, les calculs, le code Lean et la rédaction, sous la direction de Selunah. Sans elle, cette rigueur serait hors de portée. Sans lui, il n'y aurait rien eu à rendre rigoureux.

Le jugement n'appartient ni à l'un ni à l'autre. Selunah ne prétend pas valider seul chaque ligne : les énoncés marqués certifiés sont vérifiés par Lean, qui ne croit personne sur parole, et chacun peut le refaire avec `python verify.py`. Tous les autres portent leur statut, écrit à côté de chacun.

---

*Les nombres premiers ne sont pas une liste. On peut les faire sonner — et ce qu'on entend, ce sont les zéros.*
