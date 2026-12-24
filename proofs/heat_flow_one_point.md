# Flot de chaleur en un point : RH, complète monotonie et matrices de Hankel

*Preuve du Théorème 4.6 de l'article.*

Auteur : Selunah

---

Les notations sont celles du § 4 de l'article : $G_{S,\tau}$ est le flot de chaleur de D7, et $W_S(\gamma_\rho)$ désigne le poids $\mathcal W_S(\rho)$ de D6. La formule explicite utilisée ci-dessous est celle du § 4 (D7), qui vaut sans RH.

On pose g(τ) := G_{S,τ}(0) et m_k(τ) := (−1)^k g^{(k)}(τ) = (−1)^k ∂_x^{2k}G_{S,τ}(0).

**Théorème.** Pour tout ensemble fini S de nombres premiers, les quatre énoncés suivants sont équivalents :
- (RH) : tous les zéros non triviaux de ζ sont sur Re s = ½ ;
- (CM) : τ ↦ g(τ) est complètement monotone sur (0, ∞) ;
- (H∞) : pour tout τ > 0 et tout K, la matrice de Hankel (m_{i+j}(τ))_{0≤i,j≤K} est définie positive ;
- (H_{τ₀}) : il existe τ₀ > 0 tel que, pour tout K, la matrice de Hankel (m_{i+j}(τ₀))_{0≤i,j≤K} soit semi-définie positive.

**Ingrédient (formule explicite).** Elle donne, sans RH :

g(τ) = Σ_ρ a_ρ e^{−τλ_ρ}, avec λ_ρ = γ_ρ² et a_ρ = W_S(γ_ρ).

La série converge absolument et uniformément pour τ ≥ τ₁ > 0, car |a_ρ| ≤ 4^{|S|} et Re λ_ρ ≥ (Im ρ)² − ¼. De plus Re λ_ρ > 0 pour tout zéro, puisqu'aucun zéro non trivial ne vérifie |Im ρ| ≤ ½ (le premier est à la hauteur 14,13…) : g(τ) tend donc vers 0 quand τ → +∞.

**(RH) ⟹ (CM) et (H∞).** Les γ_ρ sont réels et a_ρ = Π|1 − p^{−1/2+iγ}|² > 0. Donc :
- g est un mélange positif d'exponentielles e^{−τλ} avec λ > 0 : g est complètement monotone ;
- m_k(τ) = Σ μ_n λ_n^k avec μ_n > 0 et une infinité de λ_n distincts : c'est une suite de moments de Stieltjes, et les matrices de Hankel sont définies positives.

**(H∞) ⟹ (CM).** On fixe τ.
- Hamburger donne une mesure ν_τ ≥ 0 sur ℝ telle que m_k(τ) = ∫t^k dν_τ.
- g est holomorphe sur Re > 0, donc sa série de Taylor en τ a un rayon ≥ τ. Pour r < τ, on a ∫cosh(rt) dν_τ = Σ m_{2k} r^{2k}/(2k)! < ∞.
- Par Fubini, g(τ − z) = Σ m_k z^k/k! = ∫e^{zt} dν_τ(t) pour |z| < τ.
- Donc, pour s ∈ (0, 2τ), g(s) est la transformée de Laplace bilatérale de la mesure positive e^{τt}dν_τ.
- Ces représentations se recollent, par unicité de la transformée de Laplace bilatérale sur les bandes communes, en g(s) = ∫e^{−st} dν(t) pour tout s > 0.
- Comme g(s) → 0 quand s → +∞, ν ne charge pas ]−∞, 0] : g est complètement monotone.

**(CM) ⟹ (RH).**
- Bernstein donne g(τ) = ∫_{[0,∞)} e^{−τλ} dμ(λ) avec μ ≥ 0.
- On pose L(w) = ∫_1^∞ g(τ) e^{τw} dτ. Cette intégrale converge pour Re w < 0 ; on ne l'emploie que là.
- **Côté mesure.** Pour Re w < 0, Fubini donne L(w) = ∫ e^{−(λ−w)}/(λ − w) dμ(λ). Le second membre, noté W_μ(w), est holomorphe sur ℂ ∖ [0, ∞). En effet, il est majoré par e^{Re w}e^{−λ}/dist(w, [0, ∞)), qui est intégrable puisque ∫e^{−λ}dμ = g(1) < ∞. W_μ est donc le prolongement holomorphe de L à ℂ ∖ [0, ∞).
- **Côté zéros.** Pour Re w < min(0, inf Re λ_ρ), Fubini est justifié et donne L(w) = Σ_ρ a_ρ e^{w−λ_ρ}/(λ_ρ − w) =: W_Z(w). La série W_Z converge localement uniformément hors des λ_ρ. Elle est donc méromorphe sur ℂ, avec un pôle simple en chaque valeur λ_*.
- **Raccord.** On a W_μ = L = W_Z sur le demi-plan Re w < min(0, inf Re λ_ρ).
- **Le résidu ne s'annule pas.** Le résidu en λ_* vaut −Σ_{ρ: λ_ρ=λ_*} a_ρ. Les zéros de même λ sont ρ et 1 − ρ, avec multiplicité. W_S est paire, donc les deux termes sont égaux et s'ajoutent. Enfin W_S(γ_ρ) ≠ 0, sinon p^{ρ−1} = 1 ou p^{−ρ} = 1, ce qui forcerait Re ρ ∈ {0, 1}, alors que les zéros non triviaux sont dans la bande ouverte 0 < Re ρ < 1 (Hadamard, de la Vallée Poussin). Le résidu vaut donc −2·mult·W_S(γ_ρ) ≠ 0.
- **Conclusion par le théorème d'identité.** L'ouvert ℂ ∖ ([0,∞) ∪ {λ_ρ}) est connexe, et les deux prolongements W_μ et W_Z y coïncident. Aucun λ_ρ ne peut donc se trouver hors de [0, ∞). Ainsi γ_ρ² ≥ 0, et γ_ρ est réel : c'est RH. ∎

**(H∞) ⟹ (H_{τ₀})** est immédiat : une matrice définie positive est semi-définie positive.

**(H_{τ₀}) ⟹ (CM) : une seule température suffit.** On fixe τ₀ > 0 tel que toutes les matrices de Hankel (m_{i+j}(τ₀)) soient semi-définies positives.
1. *Hamburger.* Il existe une mesure ν ≥ 0 sur ℝ telle que m_k(τ₀) = ∫t^k dν(t) pour tout k : la semi-définie positivité de toutes les matrices de Hankel suffit à l'existence d'une telle mesure [ST, chap. I]. Son unicité ne sert pas.
2. *Série de Taylor.* g est holomorphe sur Re s > 0 : la série Σ_ρ a_ρ e^{−sλ_ρ} y converge localement uniformément, car |a_ρ| ≤ 4^{|S|}, Re λ_ρ ≥ (Im ρ)² − ¼ et |Im λ_ρ| ≤ |Im ρ|. La série de Taylor de g en τ₀ a donc un rayon ≥ τ₀ : g(τ₀ − z) = Σ_k m_k(τ₀) z^k/k! pour |z| < τ₀.
3. *Moments exponentiels.* Pour 0 ≤ r < τ₀, la série à termes positifs Σ_k m_{2k}(τ₀) r^{2k}/(2k)! converge (c'est la partie paire de la série précédente). Par Tonelli, elle vaut ∫cosh(rt) dν(t). Donc ∫e^{r|t|} dν < ∞ pour tout r < τ₀, et, par Fubini, g(τ₀ − z) = ∫e^{zt} dν(t) pour |z| < τ₀. Avec dν̃ = e^{τ₀t} dν ≥ 0, cela s'écrit
   g(s) = ∫_ℝ e^{−st} dν̃(t) pour 0 < s < 2τ₀,
   et, par le théorème d'identité, pour tout s complexe de la bande 0 < Re s < 2τ₀, où l'intégrale converge absolument.
4. *Coupure.* On écrit ν̃ = ν̃₊ + ν̃₋, selon t ≥ 0 et t < 0, et F₊(s) = ∫_{t≥0} e^{−st} dν̃, F₋(s) = ∫_{t<0} e^{−st} dν̃. L'intégrale F₊ converge sur (0, 2τ₀), donc sur tout le demi-plan Re s > 0, où F₊ est holomorphe. L'intégrale F₋ converge pour Re s < σ₂, avec σ₂ ≥ 2τ₀, et F₋ y est holomorphe.
5. *Landau–Pringsheim–Widder.* Pour une mesure positive, le point réel de l'abscisse de convergence d'une transformée de Laplace est une singularité [Wid, chap. II, Th. 5b]. On l'applique à Φ(w) = F₋(−w) = ∫_{u>0} e^{−wu} dβ(u), où β est l'image de ν̃₋ par t ↦ −t : l'abscisse de convergence de Φ est −σ₂. Si σ₂ était fini, F₋ serait donc singulière en s = σ₂. Or F₋ = g − F₊ sur la bande 0 < Re s < 2τ₀, et g − F₊ est holomorphe sur Re s > 0, donc au voisinage de σ₂ : c'est un prolongement holomorphe de F₋ à travers σ₂. Contradiction. Donc σ₂ = +∞.
6. *La partie négative est nulle.* Pour tout s > 0, g(s) = F₊(s) + F₋(s), par prolongement analytique depuis la bande. Si ν̃₋ ≠ 0, alors F₋(s) = ∫_{t<0} e^{s|t|} dν̃ tend vers +∞ quand s → +∞ (convergence monotone), alors que F₊ ≥ 0 et que g(s) → 0 (voir l'ingrédient ci-dessus). Donc ν̃₋ = 0, et
   g(s) = ∫_{[0,∞)} e^{−st} dν̃(t) pour tout s > 0 :
   g est complètement monotone.

Avec (CM) ⟹ (RH) ci-dessus, on obtient (H_{τ₀}) ⟹ (RH). Les quatre énoncés sont donc équivalents, et, pour chaque τ₀ > 0 pris séparément, RH équivaut à la positivité de toutes les matrices de Hankel en τ₀. ∎

**Références.** [Wid] D. V. Widder, *The Laplace Transform*, Princeton University Press, 1941 ; chap. II, Th. 5b (le point réel de l'axe de convergence est singulier quand la mesure est positive). [ST] J. A. Shohat et J. D. Tamarkin, *The Problem of Moments*, American Mathematical Society, 1943 ; chap. I (théorème de Hamburger).

**Remarque.** L'argument du pas « (H∞) ⟹ (CM) » ci-dessus recolle les représentations obtenues à toutes les températures. Les étapes 4 à 6 le remplacent par un argument à une seule température ; le reste de la preuve est inchangé.
