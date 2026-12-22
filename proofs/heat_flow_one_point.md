# Flot de chaleur en un point : RH, complète monotonie et matrices de Hankel

*Preuve du Théorème 4.6 de l'article.*

Auteur : Selunah

---

Les notations sont celles du § 4 de l'article : $G_{S,\tau}$ est le flot de chaleur de D7, et $W_S(\gamma_\rho)$ désigne le poids $\mathcal W_S(\rho)$ de D6. La formule explicite utilisée ci-dessous est celle du § 4 (D7), qui vaut sans RH.

On pose g(τ) := G_{S,τ}(0) et m_k(τ) := (−1)^k g^{(k)}(τ) = (−1)^k ∂_x^{2k}G_{S,τ}(0).

**Théorème.** Pour tout ensemble fini S de nombres premiers, les trois énoncés suivants sont équivalents :
- (RH) : tous les zéros non triviaux de ζ sont sur Re s = ½ ;
- (CM) : τ ↦ g(τ) est complètement monotone sur (0, ∞) ;
- (H∞) : pour tout τ > 0 et tout K, la matrice de Hankel (m_{i+j}(τ))_{0≤i,j≤K} est définie positive.

**Ingrédient (formule explicite).** Elle donne, sans RH :

g(τ) = Σ_ρ a_ρ e^{−τλ_ρ}, avec λ_ρ = γ_ρ² et a_ρ = W_S(γ_ρ).

La série converge absolument et uniformément pour τ ≥ τ₀ > 0, car |a_ρ| ≤ 4^{|S|} et Re λ_ρ ≥ (Im ρ)² − ¼.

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
- On pose L(w) = ∫_1^∞ g(τ) e^{τw} dτ. Cette intégrale ne converge que pour Re w < 0 ; on ne l'emploie que là.
- **Côté mesure.** Pour Re w < 0, Fubini donne L(w) = ∫ e^{−(λ−w)}/(λ − w) dμ(λ). Le second membre, noté W_μ(w), est holomorphe sur ℂ ∖ [0, ∞). En effet, il est majoré par e^{Re w}e^{−λ}/dist(w, [0, ∞)), qui est intégrable puisque ∫e^{−λ}dμ = g(1) < ∞. W_μ est donc le prolongement holomorphe de L à ℂ ∖ [0, ∞).
- **Côté zéros.** Pour Re w < min(0, inf Re λ_ρ), Fubini est justifié et donne L(w) = Σ_ρ a_ρ e^{w−λ_ρ}/(λ_ρ − w) =: W_Z(w). La série W_Z converge localement uniformément hors des λ_ρ. Elle est donc méromorphe sur ℂ, avec un pôle simple en chaque valeur λ_*.
- **Raccord.** On a W_μ = L = W_Z sur le demi-plan Re w < min(0, inf Re λ_ρ).
- **Le résidu ne s'annule pas.** Le résidu en λ_* vaut −Σ_{ρ: λ_ρ=λ_*} a_ρ. Les zéros de même λ sont ρ et 1 − ρ, avec multiplicité. W_S est paire, donc les deux termes sont égaux et s'ajoutent. Enfin W_S(γ_ρ) ≠ 0, sinon p^{ρ−1} = 1 ou p^{−ρ} = 1, ce qui forcerait Re ρ ∈ {0, 1}, alors que les zéros non triviaux sont dans la bande ouverte 0 < Re ρ < 1 (Hadamard, de la Vallée Poussin). Le résidu vaut donc −2·mult·W_S(γ_ρ) ≠ 0.
- **Conclusion par le théorème d'identité.** L'ouvert ℂ ∖ ([0,∞) ∪ {λ_ρ}) est connexe, et les deux prolongements W_μ et W_Z y coïncident. Aucun λ_ρ ne peut donc se trouver hors de [0, ∞). Ainsi γ_ρ² ≥ 0, et γ_ρ est réel : c'est RH. ∎

**Ce qui reste ouvert.** À un τ FIXÉ, le sens (H_τ) ⟹ (RH) n'est pas démontré.
