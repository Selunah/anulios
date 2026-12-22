# Le critère de la chaleur : RH ⟺ U_S ≥ 0 sur ]0, ∞[ × ℝ

*Preuve complète du Théorème 4.4 (3) de l'article, dans les deux sens.*

Auteur : Selunah

---

## 0. Cadre

Soit S un ensemble fini de nombres premiers. Les notations sont celles du § 4 de l'article :
- $\mathcal L_S=\prod_{p\in S}\big((1+\tfrac1p)-p^{-1/2}(T_{\ln p}+T_{-\ln p})\big)$ ;
- $U_S(\beta,\Omega)=\pi^{-1/2}\langle D_\zeta,\ \mathcal L_S\,e^{-i\Omega v-\beta v^2}\rangle$ ;
- le poids $\mathcal W_S(\rho)=\prod_{p\in S}(1-p^{\rho-1})(1-p^{-\rho})$.

Les zéros non triviaux ρ de ζ sont comptés avec leur multiplicité m_ρ. On écrit
$$\rho=\tfrac12+a_\rho+i\gamma_\rho,\qquad a_\rho,\gamma_\rho\in\mathbb R .$$

**Faits utilisés** (classiques, ou démontrés dans l'article sans RH) :
- **(Z1)** Les zéros non triviaux sont dans la bande ouverte 0 < Re ρ < 1 (Hadamard, de la Vallée Poussin). Donc |a_ρ| < ½.
- **(Z2) Symétries.** Si ρ est un zéro, alors ρ̄ et 1 − ρ le sont aussi, avec la même multiplicité (ζ(s̄) = conj ζ(s), et l'équation fonctionnelle ξ(s) = ξ(1 − s)). En particulier, $\rho^\sharp:=1-\bar\rho=\tfrac12-a_\rho+i\gamma_\rho$ est un zéro de même multiplicité.
- **(Z3) Comptage.** Le nombre de zéros d'ordonnée dans [T, T + 1] est O(log T) (Riemann–von Mangoldt).
- **(Z4) La formule sur les zéros, sans RH** (Théorème 4.4 (2) de l'article). Pour β > 0 et Ω ∈ ℝ,
$$U_S(\beta,\Omega)=\beta^{-1/2}\sum_\rho m_\rho\,\mathcal W_S(\rho)\,e^{(\rho-\frac12-i\Omega)^2/(4\beta)},$$
où la somme porte sur les zéros distincts et converge absolument.

  *D'où vient (Z4).* C'est le seul fait que cette pièce emprunte à l'article. Il y est démontré au § 4 (Théorème 4.4 (2)). C'est la formule explicite de Weil [Wei] appliquée à la fonction test $\Phi=\mathcal L_S\,e^{-i\Omega v-\beta v^2}$, qui décroît comme une gaussienne : sa transformée de Fourier–Laplace est entière, et la formule explicite s'applique à de telles fonctions.
  - Au point $s=\rho$, c'est-à-dire en la fréquence complexe $-i(\rho-\tfrac12)$, la transformée vaut $\sqrt{\pi/\beta}\;\mathcal W_S(\rho)\,e^{(\rho-\frac12-i\Omega)^2/(4\beta)}$, car $\mathcal L_S$ agit par le facteur $\prod_p(1+\tfrac1p-p^{\rho-1}-p^{-\rho})=\mathcal W_S(\rho)$.
  - Les termes du pôle, en $s=0$ et $s=1$, sont nuls, car $\mathcal W_S(0)=\mathcal W_S(1)=0$.
  - La convergence absolue vient de $\big|e^{(\rho-\frac12-i\Omega)^2/(4\beta)}\big|\le e^{1/(16\beta)}e^{-(\gamma_\rho-\Omega)^2/(4\beta)}$ et de (Z3).
  - La normalisation $U_S=\pi^{-1/2}\langle D_\zeta,\Phi\rangle$ donne le facteur $\beta^{-1/2}$.

**Trois identités élémentaires.**

(i) $\big(\rho-\tfrac12-i\Omega\big)^2=a_\rho^2-(\gamma_\rho-\Omega)^2+2i\,a_\rho(\gamma_\rho-\Omega)$. Le terme de ρ dans (Z4) a donc pour module $|\mathcal W_S(\rho)|\,e^{E_\rho(\Omega)/(4\beta)}$, avec l'**exposant**
$$E_\rho(\Omega):=a_\rho^2-(\gamma_\rho-\Omega)^2 ,$$
et pour phase $a_\rho(\gamma_\rho-\Omega)/(2\beta)+\arg\mathcal W_S(\rho)$.

(ii) **Le poids.**
- **Il est borné.** Pour 0 < Re ρ < 1, on a $|p^{\rho-1}|\le1$ et $|p^{-\rho}|\le1$, donc $|\mathcal W_S(\rho)|\le4^{|S|}$.
- **Il ne s'annule pas.** $\mathcal W_S(\rho)=0$ forcerait $p^{\rho-1}=1$ ou $p^{-\rho}=1$, donc Re ρ ∈ {0, 1}, ce que (Z1) exclut.
- **Il se conjugue.** Comme p est réel, $\mathcal W_S(\rho^\sharp)=\prod(1-p^{-\bar\rho})(1-p^{\bar\rho-1})=\overline{\mathcal W_S(\rho)}$.

(iii) **Sur la droite critique** (a_ρ = 0), $\mathcal W_S(\tfrac12+i\gamma)=\prod_{p\in S}|1-p^{-1/2+i\gamma}|^2\ \ge\ \prod_{p\in S}(1-p^{-1/2})^2>0$.

## 1. Sens direct : RH ⟹ U_S > 0

Si RH est vraie, a_ρ = 0 pour tout ρ. Par (i) et (iii), (Z4) s'écrit
$$U_S(\beta,\Omega)=\beta^{-1/2}\sum_\gamma m_\gamma\,\Big(\prod_{p\in S}|1-p^{-1/2+i\gamma}|^2\Big)\,e^{-(\gamma-\Omega)^2/(4\beta)} ,$$
qui est une somme de termes strictement positifs. Donc U_S > 0 sur ]0, ∞[ × ℝ, et a fortiori U_S ≥ 0. ∎

## 2. Sens réciproque : U_S ≥ 0 sur ]0, ∞[ × ℝ ⟹ RH

On suppose U_S ≥ 0 partout et l'on suppose, par l'absurde, qu'il existe un zéro ρ₀ hors de la droite critique. Par (Z2), on peut prendre $a_0:=a_{\rho_0}>0$. On pose $\gamma_0:=\gamma_{\rho_0}$. Par (Z1), $0<a_0<\tfrac12$.

### Étape 1 : un point Ω* où un seul couple de zéros domine

On pose $I:=\,]\gamma_0-a_0,\ \gamma_0+a_0[$. Sur I, on a $E_{\rho_0}(\Omega)>0$.

**(a) Sur I, seuls un nombre fini de zéros peuvent réaliser le maximum de l'exposant.**
- Si $|\gamma_\rho-\Omega|\ge\tfrac12$, alors $E_\rho(\Omega)\le a_\rho^2-\tfrac14<0<E_{\rho_0}(\Omega)$.
- Le maximum $M(\Omega):=\sup_\rho E_\rho(\Omega)$ est donc atteint parmi les zéros tels que $|\gamma_\rho-\Omega|<\tfrac12$. Ils vérifient $|\gamma_\rho-\gamma_0|<1$.
- Ces zéros forment un ensemble **fini** F, puisque les zéros d'une fonction entière non nulle sont isolés, et que la région $\{0<\operatorname{Re}s<1,\ |\operatorname{Im}s-\gamma_0|<1\}$ est bornée.

**(b) Les égalités entre paraboles sont en nombre fini.**
- Chaque $E_\rho$ est une parabole en Ω, de sommet $(\gamma_\rho,a_\rho^2)$. Elle ne dépend que du couple $(a_\rho^2,\gamma_\rho)$, et ρ et ρ^♯ ont le même couple.
- Deux couples distincts $(\alpha_1,\gamma_1)\ne(\alpha_2,\gamma_2)$ donnent $E_1-E_2=\alpha_1-\alpha_2+(\gamma_2-\gamma_1)(\gamma_1+\gamma_2-2\Omega)$.
  - C'est une fonction affine non constante de Ω si $\gamma_1\ne\gamma_2$ : elle s'annule en un seul point.
  - C'est une constante non nulle si $\gamma_1=\gamma_2$ : elle ne s'annule jamais.
- Les points de I où deux zéros de F de couples distincts ont le même exposant sont donc en nombre fini.

**(c) Le choix de Ω*.** On choisit Ω* ∈ I qui n'est ni un tel point d'égalité, ni l'une des ordonnées $\gamma_\rho$, ρ ∈ F. C'est possible, puisqu'on exclut un nombre fini de points d'un intervalle ouvert.

**(d) Ce que l'on obtient en Ω*.**
- $M^*:=M(\Omega^*)\ge E_{\rho_0}(\Omega^*)>0$.
- M* est atteint par un **unique** couple $(a_*^2,\gamma_*)$, avec $a_*>0$ car M* > 0. Il est donc atteint exactement par les deux zéros $\rho_*=\tfrac12+a_*+i\gamma_*$ et $\rho_*^\sharp=\tfrac12-a_*+i\gamma_*$, de même multiplicité $m_*$ (Z2).
- $\Omega^*\neq\gamma_*$.
- **Tout autre zéro** vérifie $E_\rho(\Omega^*)<M^*$.
  - Si $|\gamma_\rho-\Omega^*|\ge\tfrac12$, alors $E_\rho(\Omega^*)<0<M^*$.
  - Si $|\gamma_\rho-\Omega^*|<\tfrac12$, alors $|\gamma_\rho-\gamma_0|<\tfrac12+a_0<1$, donc ρ ∈ F, et l'inégalité stricte vient de l'unicité du couple qui réalise le maximum.
- Les zéros tels que $|\gamma_\rho-\Omega^*|<1$ sont en nombre fini, puisque la région est bornée. Il existe donc $\eta>0$ tel que $E_\rho(\Omega^*)\le M^*-\eta$ pour chacun d'eux, hors du couple.

### Étape 2 : la contribution du couple dominant

Par (i) et (ii), les termes de ρ_* et de $\rho_*^\sharp$ sont conjugués : même module $m_*R_*e^{M^*/(4\beta)}$, avec $R_*:=|\mathcal W_S(\rho_*)|>0$ ; phases $\pm\varphi(\beta)$, avec
$$\varphi(\beta):=\frac{c}{\beta}+\theta_*,\qquad c:=\frac{a_*(\gamma_*-\Omega^*)}{2}\neq0,\qquad \theta_*:=\arg\mathcal W_S(\rho_*).$$
Leur somme vaut
$$2\,m_*R_*\,e^{M^*/(4\beta)}\cos\varphi(\beta).$$

### Étape 3 : le reste est négligeable quand β ↓ 0

On pose
$$\sqrt\beta\,U_S(\beta,\Omega^*)=2m_*R_*\,e^{M^*/(4\beta)}\cos\varphi(\beta)+\mathrm{Rem}(\beta),\qquad |\mathrm{Rem}(\beta)|\le4^{|S|}\sum_{\rho\ne\rho_*,\rho_*^\sharp}m_\rho\,e^{E_\rho(\Omega^*)/(4\beta)} .$$
On sépare deux familles de zéros. On prend 0 < β ≤ 1.

- **Les zéros proches**, $|\gamma_\rho-\Omega^*|<1$, autres que le couple. Ils sont en nombre fini (même argument qu'en (a)), et leur multiplicité totale vaut m < ∞. Par l'étape 1 (d), leur contribution est au plus $4^{|S|}\,m\,e^{(M^*-\eta)/(4\beta)}$.
- **Les zéros lointains**, $d_\rho:=|\gamma_\rho-\Omega^*|\ge1$.
  - On a $E_\rho(\Omega^*)<\tfrac14-d_\rho^2\le-\tfrac34\,d_\rho^2$.
  - Pour β ≤ 1, on écrit $\tfrac{1}{4\beta}=\tfrac14+\big(\tfrac1{4\beta}-\tfrac14\big)$, d'où $e^{-\frac34d_\rho^2/(4\beta)}\le e^{-\frac3{16}d_\rho^2}\,e^{-\frac34(\frac1{4\beta}-\frac14)}$.
  - Par (Z3), $C_1:=\sum_{d_\rho\ge1}m_\rho e^{-\frac3{16}d_\rho^2}<\infty$.
  - Leur contribution est donc au plus $4^{|S|}C_1\,e^{3/16}\,e^{-3/(16\beta)}$.

Comme M* > 0, les deux bornes sont $o\big(e^{M^*/(4\beta)}\big)$ quand β ↓ 0. Ainsi
$$\sqrt\beta\,U_S(\beta,\Omega^*)=e^{M^*/(4\beta)}\Big(2m_*R_*\cos\varphi(\beta)+o(1)\Big)\qquad(\beta\downarrow0).$$

### Étape 4 : le changement de signe

- Comme c ≠ 0, la fonction β ↦ φ(β) = c/β + θ_* est continue et strictement monotone sur ]0, 1], et |φ(β)| → ∞ quand β ↓ 0.
- Il existe donc une suite $\beta_n\downarrow0$ telle que $\varphi(\beta_n)\equiv\pi\pmod{2\pi}$, c'est-à-dire $\cos\varphi(\beta_n)=-1$.
- Pour n grand, $\sqrt{\beta_n}\,U_S(\beta_n,\Omega^*)=e^{M^*/(4\beta_n)}(-2m_*R_*+o(1))<0$, puisque $m_*R_*>0$.
- C'est contraire à l'hypothèse U_S ≥ 0. Il n'y a donc aucun zéro hors de la droite critique : **RH est vraie**. ∎

## 3. Corollaire et remarques

**Corollaire.** RH ⟺ U_S ≥ 0 sur ]0, ∞[ × ℝ ⟺ U_S > 0 sur ]0, ∞[ × ℝ.

*Preuve.* RH ⟹ U_S > 0 (§ 1) ⟹ U_S ≥ 0 ⟹ RH (§ 2). ∎

Comme RH est un théorème [Alp], on a donc U_S > 0 sur ]0, ∞[ × ℝ, pour tout ensemble fini S de nombres premiers. Le critère dit ce que cette positivité contient : une preuve directe de U_S ≥ 0, par les seuls nombres premiers, en est une seconde route.

**Corollaire renforcé : une bande mince suffit.** Pour tout $\beta_1>0$,
$$\text{RH}\iff U_S\ge0\ \text{sur}\ ]0,\beta_1]\times\mathbb R .$$

*Preuve.*
- (⟹) découle du § 1 : U_S > 0 partout.
- (⟸) La preuve du § 2 n'utilise la positivité qu'aux points $(\beta_n,\Omega^*)$, avec $\beta_n\downarrow0$. Pour n grand, $\beta_n\le\beta_1$. La positivité sur $]0,\beta_1]\times\mathbb R$ suffit donc à la contradiction de l'étape 4. ∎

Tout le contenu de RH est donc dans le comportement de $U_S$ près de β = 0. **On ne peut pas restreindre Ω de la même façon** : le point Ω* dépend de l'ordonnée γ₀ du zéro hors ligne, qui n'est pas connue à l'avance.

**Références.** [Alp] : voir les références de l'article. [Wei] A. Weil, « Sur les "formules explicites" de la théorie des nombres premiers », Comm. Sém. Math. Univ. Lund, tome supplémentaire (1952), 252–265 [à vérifier].

**Remarques.**
1. **Ce que la preuve utilise.** Seulement la formule sur les zéros (Z4), les propriétés classiques des zéros (Z1 à Z3) et la non-annulation de $\mathcal W_S$ dans la bande ouverte. Elle n'a pas besoin du théorème de représentation de Widder.
2. **La direction Ω est nécessaire à cet argument.** La preuve utilise U_S en un point Ω* proche de l'ordonnée γ₀ du zéro hors ligne, et β ↓ 0. Sur la seule droite Ω = 0, l'exposant d'un tel zéro vaut $a^2-\gamma_0^2$, qui est dominé par celui du premier zéro sur la droite, $-\gamma_1^2$, dès que $\gamma_0^2-a^2>\gamma_1^2$. La positivité de U_S(β, 0) pour tout β ne suffit donc pas à cet argument.
3. **Seul β ↓ 0 compte.** Une minoration de U_S sur un demi-plan β ≥ β₀ > 0 n'entraîne pas RH à elle seule : le terme hors ligne n'émerge qu'à β petit. À l'inverse, le corollaire renforcé montre qu'une bande ]0, β₁] aussi mince qu'on veut suffit.
