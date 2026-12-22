# Le terme archimédien de la forme de Weil : ses deux écritures

*Identité utilisée pour la queue $|\Omega|\ge50$ du Théorème 4.2 de l'article (positivité des atomes modulés).*

Auteur : Selunah

---

La forme de Weil est celle de la définition D1 de l'article. L'identité ci-dessous, la forme de Fourier du terme archimédien, $A(f)=\frac1{2\pi}\int\hat f(r)\,a(r)\,dr$ avec $a(r)=\operatorname{Re}\psi(\tfrac14+\tfrac{ir}2)-\ln\pi$, ne dépend pas de RH. La formule explicite est un résultat classique (Weil).

Soit f paire, assez régulière et décroissante, et f̂(r) = ∫ f(u) e^{iru} du. La formule explicite s'écrit :

Σ_ρ f̂(γ_ρ) = f̂(i/2) + f̂(−i/2) + A(f) − 2 Σ_n Λ(n) n^{−1/2} f(ln n), avec γ_ρ = (ρ − ½)/i.

L'archimédien a deux formes :

A(f) = (1/2π) ∫ f̂(r) [Re ψ(¼ + ir/2) − ln π] dr = −(ln π + γ_E) f(0) + 2 ∫_0^∞ (e^{−2u} f(0) − e^{−u/2} f(u)) / (1 − e^{−2u}) du.

**Passage de l'une à l'autre.** On part de la formule de Gauss :

ψ(s) = −γ_E + ∫_0^∞ (e^{−t} − e^{−st}) / (1 − e^{−t}) dt, pour s = ¼ + ir/2.

On utilise ensuite (1/2π) ∫ f̂(r) cos(rt/2) dr = f(t/2), puis le changement de variable t = 2u.

**Contrôle numérique.** Le témoin donne un écart de 1,8·10⁻³⁷ entre les deux formes, à dps 50.

**Forme de la définition D1 de l'article.** On y écrit A(f) = c₀ f(0) + ∫_0^∞ w(u)(f(0) − f(u)) du, avec c₀ = ψ(¼) − ln π et w(u) = 2e^{−u/2}/(1 − e^{−2u}). C'est la même formule, car ∫_0^∞ 2(e^{−2u} − e^{−u/2})/(1 − e^{−2u}) du = ψ(¼) + γ_E.
