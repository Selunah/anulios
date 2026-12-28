# numerics/

Ce dossier contient les scripts qui reproduisent les valeurs numériques de l'article, avec les sorties enregistrées et les scellés d'avant exécution.

**Pour les lancer.** Chaque script se lance depuis ce dossier, en chemins relatifs, avec Python 3. Il faut `mpmath` pour tous, `numpy` et `scipy` pour `OA_verif.py`, et `matplotlib` pour `figure_feuille.py`. **La commande exacte de chaque script, et le temps qu'il prend, sont écrits en tête de son fichier.**

| Script | Ce qu'il calcule | Durée | Sorties enregistrées | Scellé |
| :--- | :--- | ---: | :--- | :--- |
| `table1_pinceau.py` | Table 1 : les fréquences ω_k(h, a) du pinceau, calculées à partir des seuls premiers (dps 60 et 110), et un recoupement par 1 000 zéros | 135 s | `sortie_table1.json`, `table1_omega.csv`, `console_table1.txt` | `SCELLE_TABLE1_v1b.txt` |
| `table2_pinceau_cubique.py` | Table 2 : les mêmes fréquences sur des B-splines cubiques, calculées à partir des seuls premiers (dps 50 et 80), et un recoupement par 1 000 zéros | 1 285 s | `sortie_table2.json`, `table2_omega.csv`, `console_table2.txt` | `SCELLE_TABLE2_v1.txt` |
| `OA_certif_intervalles.py` | Théorème 4.5, étape β₀ = 16,92 : minoration de √π U_{2,3} par arithmétique d'intervalles (les bornes globales, puis trois plages en Ω) | 274 s | `OA_certif_globaux_sortie.txt`, `OA_certif_plage1_sortie.txt`, `OA_certif_plage2_sortie.txt`, `OA_certif_plage3_sortie.txt` | `SCELLE_OA_CERTIF_INTERVALLES_v1b.txt` |
| `certif_palier.py` | Théorème 4.5, étape β₀ = 8 : la même minoration, les phases étant exactes sur toute la bande | 160 s | `sortie_certif_palier1_beta8.txt`, `stdout_palier1_beta8.txt` | `SCELLE_PALIER1_v1.txt` |
| `certif_palier_B.py` | Théorème 4.5, étape β₀ = 4 : la queue en Ω est traitée par les phases sur le tore | 296 s | `sortie_certifB_palier2_beta4.txt`, `stdout_palier2_beta4.txt` | `SCELLE_PALIER2_v1.txt` |
| `certif_palier_B2.py` | Théorème 4.5, étape β₀ = 2, la plus basse : bande en trois plages, puis la queue sur le tore | 4 × ~380 s | `sortie_certifB2_p3a.txt`, `…_p3b.txt`, `…_p3c.txt`, `…_p3q.txt`, et le témoin `sortie_certifB2_essaiB2_beta4.txt` | `SCELLE_PALIER3_v1.txt` |
| `OA_verif.py` | Évaluation flottante indépendante de U_{2,3}, côté premiers et côté zéros (1 000 zéros) ; importée par `OA_certif_intervalles.py` pour un contrôle de cohérence | 68 s | `OA_verif_sortie.txt` | (avec `OA_certif_intervalles.py`) |
| `controle_hschur2_v2.py` | Théorème 4.2 : contrôle indépendant, côté Fourier, de la positivité des atomes modulés | 112 s | `sortie_controle_hschur2.txt` | `SCELLE_HSCHUR2_v2.txt` |
| `figure_feuille.py` | La figure de la Feuille : les fréquences de la Table 1 et les trois premières ordonnées, en SVG et en PNG à 300 dpi, écrits dans `../figures/` | 4 s | `figure_feuille_fr.*`, `figure_feuille_en.*` (dans `figures/`) | — |

Les durées sont celles d'une machine de bureau ordinaire, un seul fil par script. En les lançant l'un après l'autre, comptez environ une heure pour tout le dossier.

**Donnée d'entrée :** `zeros_1000.txt`, les 1 000 premières ordonnées positives γ_k des zéros de ζ. Elle ne sert qu'aux recoupements côté zéros ; aucun zéro n'entre dans le calcul des fréquences du pinceau ni dans les certificats d'intervalles.

**Scellés.** Chaque scellé donne les empreintes SHA-256 des fichiers tels qu'ils étaient avant l'exécution, avec leur nom d'origine. Les scripts publiés ici en diffèrent par la mise en forme de publication : chemins rendus relatifs, en-têtes et commentaires anonymisés, et deux scripts (`OA_certif_intervalles.py` et `OA_verif.py`) renommés depuis leur nom de travail, sans changement de contenu. Le calcul n'est pas modifié. Les sorties enregistrées portent le nom de travail des scripts dans leur première ligne : ce sont des enregistrements, laissés tels quels. Les fichiers de prédiction cités par les scellés ne sont pas publiés.

## Reproduction vérifiée le 22/12/2026

Les dix exécutions du tableau ont été relancées une par une, dans leur forme publiée, depuis une copie de ce dossier. Aucune n'a produit d'erreur, et toutes les valeurs sont retombées sur celles qui sont enregistrées ici :

- `table1_omega.csv`, `console_table1.txt` et `sortie_controle_hschur2.txt` sont identiques octet pour octet ;
- les quatre sorties du certificat β₀ = 16,92 et les deux sorties des paliers β₀ = 8 et β₀ = 4 sont identiques, hors durées affichées et hors le nom du script dans la ligne de titre ;
- le certificat du palier β₀ = 2 a été relancé depuis une copie neuve du dossier : la marge de la queue est identique à la vingtième décimale (0,012669984470559932485048), avec les mêmes 1054 boîtes du tore ;
- `figure_feuille.py` redonne les quatre images octet pour octet, SVG compris.

**Ajout du 23/12/2026.** `table2_pinceau_cubique.py` a été exécuté ce jour-là, après le scellé. Ses valeurs coïncident avec celles d'un premier code, où le pôle et la queue archimédienne sont en formes closes au lieu d'être intégrés numériquement, et les deux précisions (50 et 80 chiffres) donnent les mêmes valeurs sur plus de vingt chiffres. Le recoupement côté zéros du Gram cubique tient à mieux que 10⁻¹³.

**Un drapeau à expliquer.** `OA_certif_globaux_sortie.txt` se termine par `CONTROLE_POINTS_OK = False`. Ce n'est pas une erreur d'exécution, et cela n'affecte aucune des valeurs certifiées. Ce contrôle demandait deux choses à la fois : que les encadrements calculés en trois points de Ω contiennent les valeurs obtenues par une évaluation flottante indépendante, et que leur largeur soit inférieure à 0,01. La première condition est remplie aux trois points ; la seconde ne l'est pas, les largeurs valant de 0,025 à 0,11. Le drapeau dit donc seulement que ces encadrements ponctuels sont plus larges que prévu. Le certificat, lui, ne s'en sert pas : il procède par bissection sur des intervalles de Ω, et ses marges sont établies indépendamment.

**Note sur `OA_certif_globaux_sortie.txt`.** Sa ligne `CONTROLE_POINTS_OK = False` n'est pas une erreur du certificat. C'est un contrôle de cohérence annexe : en trois points (Ω = 0, 5 et 14,1347), l'évaluation flottante indépendante d'`OA_verif.py` tombe bien DANS l'encadrement par intervalles (« contenu = True » aux trois points), mais ces encadrements ponctuels sont plus larges (0,025 à 0,11) que le seuil de 0,01 fixé dans le script. Le certificat lui-même (`QUEUE_OK = True` et les trois plages) n'utilise pas ce contrôle.

## Ajout du 26/12/2026 : `note_2026-12-26/`

Les certificats de la note du 26 décembre (`NOTE_2026-12-26_FR.md`), un dossier par résultat, chacun avec son `README.md` (commande exacte, dépendances, durée, ce que la sortie certifie) :
- `stone_ln5/` : positivité de Weil sur la fenêtre ½ log 5, sans RH (§ 1, C33) ;
- `zero_enclosures/` : encadrement de γ₁, …, γ₆ par les puissances de premiers jusqu'à 11, sous RH (§ 3, C35) ;
- `signed_rigidity/` : l'inégalité R(log 2) < R(0)/2 de la rigidité signée (§ 4, C36).

Chaque sortie a été produite par le script publié, dans son dossier, le 26/12/2026.
