# Le pinceau de Hilbert–Pólya construit sur les nombres premiers : borne, convergence et obstruction

*Preuves des Théorèmes 3.1, 3.2, 3.4 et du Lemme 3.3 de l'article*

Auteur : Selunah

---

## 0. Cadre et faits utilisés

Les notations sont celles de l'article. La forme de Weil $W$ et la forme bilinéaire $B$ associée sont celles de la définition D1 :
$$W(f)=\langle D,\,f*\tilde f\rangle,\qquad D=P+A-\Pi,$$
où $P$ est le terme du pôle, $A$ la partie archimédienne de noyau $w(u)=e^{u/2}/\sinh u$, et $c_0=\psi(\tfrac14)-\ln\pi$ la constante de D1. Ici $\tilde f(x)=f(-x)$.

La transformée de Fourier est
$$\hat f(\gamma)=\int f(x)\,e^{-i\gamma x}\,dx,$$
comme dans la définition D2.

On note $Z$ l'ensemble des ordonnées $\gamma$ des zéros non triviaux de $\zeta$. Par RH, qui est un théorème [Alp], ces ordonnées sont réelles. L'ensemble $Z$ est symétrique : $\gamma\in Z$ si et seulement si $-\gamma\in Z$. On note $m_\gamma$ la multiplicité de $\gamma$. On écrit $0<\gamma_1<\gamma_2<\cdots$ pour les ordonnées positives distinctes, comme dans la définition D5.

**Faits utilisés.** Ce sont tous des théorèmes.

- **(F1)** L'hypothèse de Riemann (RH), théorème démontré [Alp]. Les énoncés qui l'utilisent portent la mention « (F1) ».
- **(F2)** La formule explicite de Weil. Pour $\varphi\in C_c^\infty$ réelle et paire,
$$\langle D,\varphi\rangle=\sum_{\gamma\in Z}m_\gamma\,\hat\varphi(\gamma),$$
la somme convergeant absolument [Wei].
- **(F3)** La formule de Riemann–von Mangoldt avec le reste de Littlewood, conséquence de RH :
$$N(T)=\frac{T}{2\pi}\log\frac{T}{2\pi}-\frac{T}{2\pi}+O\Big(\frac{\log T}{\log\log T}\Big),$$
où $N(T)$ compte les zéros non triviaux d'ordonnée dans $]0,T]$, avec multiplicité [Tit, Th. 14.13] ; [Lit].
- **(F4)** Le théorème d'échantillonnage de Beurling [Beu], et la nécessité de la densité de Landau [Lan].
- **(F5)** Le principe du min-max de Courant–Fischer pour un pinceau symétrique réel $(A,M)$ avec $M\succ0$.

**Lemme 0.1 (les trous se ferment).** Sous (F3), pour tout $\eta>0$, il existe $t_1$ tel que tout intervalle $]t,t+\eta]$ avec $t\ge t_1$ contienne une ordonnée de $Z$.

*Preuve.* Par (F3),
$$N(t+\eta)-N(t)\ \ge\ \frac{\eta}{2\pi}\Big(\log\frac{t}{2\pi}-1\Big)-\frac{2C\log(t+\eta)}{\log\log(t+\eta)} ,$$
pour une constante $C$ et $t$ assez grand. Le membre de droite tend vers $+\infty$ avec $t$, car le terme $\log t/\log\log t$ est négligeable devant $\log t$. Donc $N(t+\eta)-N(t)\ge1$ pour $t\ge t_1$. Un zéro compté dans $]t,t+\eta]$ fournit une ordonnée de $Z$ dans cet intervalle. $\square$

Le lemme ne compte pas les multiplicités : il fournit une ordonnée dans chaque intervalle. C'est ce qui sert dans la suite.

**Lemme 0.2 (représentation spectrale, F1).** Soit $g$ réelle, bornée, à variation bornée et à support compact. Cela couvre les fonctions en escalier, les chapeaux et les fonctions $C^\infty$ à support compact. Alors
$$W(g)=\sum_{\gamma\in Z}m_\gamma\,|\hat g(\gamma)|^2,$$
et la somme converge absolument. En particulier $W\ge0$ sur cet espace, et $B$ vérifie Cauchy–Schwarz :
$$|B(u,v)|^2\le W(u)\,W(v).$$

*Preuve.* La convergence absolue vient de $|\hat g(\gamma)|=O(1/|\gamma|)$ et de la densité logarithmique des ordonnées, par (F3).

Soit $\rho\ge0$ lisse, paire, d'intégrale $1$, à support compact. On pose $g_\varepsilon=g*\rho_\varepsilon$, avec $\rho_\varepsilon(x)=\varepsilon^{-1}\rho(x/\varepsilon)$. La fonction $\varphi_\varepsilon=g_\varepsilon*\tilde g_\varepsilon$ est $C_c^\infty$, réelle, paire, et de transformée $|\hat g_\varepsilon|^2=|\hat g|^2|\hat\rho(\varepsilon\,\cdot)|^2$. On applique (F2) à $\varphi_\varepsilon$ :
$$W(g_\varepsilon)=\sum_{\gamma\in Z}m_\gamma\,|\hat g(\gamma)|^2\,|\hat\rho(\varepsilon\gamma)|^2 .$$

*Passage à la limite à droite.* Pour chaque $\gamma$, $|\hat\rho(\varepsilon\gamma)|^2\to1$, et le terme est dominé par $m_\gamma|\hat g(\gamma)|^2$ car $|\hat\rho|\le1$. Le théorème de convergence dominée donne la limite $\sum m_\gamma|\hat g(\gamma)|^2$.

*Passage à la limite à gauche.* Le pôle, le terme en $c_0$ et les atomes passent à la limite. Le nombre d'atomes est fini, car le support est compact. Pour le pôle et les atomes, la convergence est uniforme.

Pour l'archimédien, on écrit $\varphi(0)-\varphi(u)=\tfrac12\|g-\tau_u g\|_2^2$ pour $\varphi=g*\tilde g$, où $\tau_u g(x)=g(x-u)$. Pour $\varphi_\varepsilon$, l'inégalité de Young donne $\|g_\varepsilon-\tau_u g_\varepsilon\|_2\le\|g-\tau_u g\|_2$. Par ailleurs
$$\|g-\tau_u g\|_2^2\le 2\|g\|_\infty\,\mathrm{TV}(g)\,|u| .$$
Sur $]0,1]$, $w(u)\,u$ est intégrable près de $0$, donc la convergence dominée s'applique. Sur $[1,\infty[$, le terme est borné par $2\|g\|_2^2$ et $w$ y est intégrable. $\square$

---

## 1. Les espaces et le pinceau

Soit $a>0$ une fenêtre et $h=a\cdot2^{-j}$ un pas dyadique, avec $N=2^j$. Les chapeaux
$$\varphi_i(x)=\max\Big(0,\,1-\frac{|x-ih|}{h}\Big),\qquad |i|\le N-1,$$
engendrent l'espace $V_{h,a}$. Leur support est contenu dans $[-a,a]$. On pose
$$M=\big(B(\varphi_i,\varphi_j)\big),\qquad A=\big(B(\varphi_i',\varphi_j')\big).$$

**Parité.** L'espace se décompose en $V=V^+\oplus V^-$, où $V^+$ et $V^-$ sont les fonctions paires et impaires de $V$. Comme $D$ est paire, $M$ et $A$ sont diagonales par blocs dans cette décomposition. Les fréquences $\omega_1\le\omega_2\le\cdots$ du pinceau entier sont la réunion des fréquences des deux secteurs.

On pose
$$R(f)=\frac{W(f')}{W(f)}.$$

**Lemme 1.1 (emboîtement).** On a $V_{h,a}\subset V_{h/2,a}$, car
$$\varphi_h(x)=\varphi_{h/2}(x)+\tfrac12\varphi_{h/2}(x-h/2)+\tfrac12\varphi_{h/2}(x+h/2),$$
et $V_{h,a}\subset V_{h,2a}$. Par le min-max, chaque $\omega_k$ décroît au sens large quand on remplace $h$ par $h/2$, ou $a$ par $2a$, tant que $M\succ0$.

---

## 2. Positivité stricte

**Proposition 2.1 (F1).** Pour tout pas dyadique $h$ et toute fenêtre $a$, on a $M_{h,a}\succ0$.

*Preuve.* La preuve repose sur les trous de $Z$ et non sur un comptage des zéros avec multiplicité.

Soit $x\ne0$ et $f=\sum_i x_i\varphi_i\in V_{h,a}$, avec $f\ne0$. La transformée est
$$\hat f(\gamma)=\hat\varphi_0(\gamma)\,e^{i\gamma(N-1)h}\,P_x(e^{-i\gamma h}),\qquad \hat\varphi_0(\gamma)=h\Big(\frac{\sin(\gamma h/2)}{\gamma h/2}\Big)^2,$$
où $P_x(z)=\sum_m x_{m-N+1}\,z^m$ est un polynôme non nul.

Les zéros réels de $\hat f$ sont donc de deux types. Les premiers sont dans $(2\pi/h)\mathbb Z\setminus\{0\}$, à cause de $\hat\varphi_0$. Les seconds vérifient $e^{-i\gamma h}=\zeta_j$, où les $\zeta_j$ sont les racines de $P_x$ de module $1$. Il n'y en a qu'un nombre fini. L'ensemble des zéros est donc une réunion finie de progressions arithmétiques de raison $2\pi/h$.

Le complémentaire de cette réunion contient des intervalles de longueur fixe $\eta>0$, arbitrairement loin. Par le Lemme 0.1, l'un d'eux contient une ordonnée $\gamma\in Z$. Pour cette ordonnée, $\hat f(\gamma)\neq0$. Par le Lemme 0.2,
$$W(f)\ \ge\ m_\gamma\,|\hat f(\gamma)|^2>0 .$$
Donc $B(f,f)>0$ pour tout $f\ne0$, ce qui donne $M\succ0$. $\square$

**Remarque.** Un comptage des zéros de $\hat f$ avec multiplicité, comparé à $N(T)$, ne suffirait pas. Une ordonnée multiple ne compte qu'une fois pour $\hat f$. L'argument ci-dessus n'a pas ce défaut.

---

## 3. Théorème 3.1 (la borne)

**Théorème 3.1 (F1).** Pour tout pas dyadique $h$ et toute fenêtre $a$, et pour tout $k\ge1$,
$$\omega_{2k-1}(h,a)\ \ge\ \gamma_k\qquad(\text{donc aussi }\omega_{2k}(h,a)\ge\gamma_k).$$
Dans chaque secteur, $\omega_k^\pm(h,a)\ge\gamma_k$.

*Preuve.* Soit $S\subset V_{h,a}$ un sous-espace de dimension $2k-1$. Les conditions $\hat f(\gamma_j)=0$ pour $j<k$ valent $2(k-1)$ conditions réelles, puisque chaque condition complexe compte pour deux. Comme $2(k-1)<2k-1$, il existe $f\ne0$ dans $S$ qui les vérifie.

Comme $f$ est réelle, $\hat f(-\gamma)=\overline{\hat f(\gamma)}$. Donc $\hat f(-\gamma_j)=0$ aussi. Les seules ordonnées de $Z$ de module $<\gamma_k$ sont $\pm\gamma_1,\dots,\pm\gamma_{k-1}$. Ainsi, pour cette $f$,
$$W(f)=\sum_{|\gamma|\ge\gamma_k}m_\gamma|\hat f(\gamma)|^2 ,$$
et cette somme est strictement positive par la Proposition 2.1.

La fonction $f'$ est en escalier, bornée, à variation bornée et à support compact. Par le Lemme 0.2, $W(f')=\sum m_\gamma|\widehat{f'}(\gamma)|^2$. Or $\widehat{f'}(\gamma)=i\gamma\hat f(\gamma)$, car $f$ est continue et nulle hors de $]-a,a[$. Donc
$$R(f)=\frac{\sum_{|\gamma|\ge\gamma_k}m_\gamma\,\gamma^2|\hat f(\gamma)|^2}{\sum_{|\gamma|\ge\gamma_k}m_\gamma|\hat f(\gamma)|^2}\ \ge\ \gamma_k^2 .$$

Le min-max donne $\omega_{2k-1}^2\ge\gamma_k^2$, car il existe une telle $f$ dans tout sous-espace de dimension $2k-1$.

Dans un secteur, $\hat f$ est réelle sur $V^+$ et imaginaire pure sur $V^-$. Une seule condition réelle par ordonnée suffit. La dimension $k$ suffit donc, et l'on obtient $\omega_k^\pm\ge\gamma_k$. $\square$

---

## 4. Approximation

La norme de forme est
$$|g|_\star^2=\|g\|_2^2+\int_0^1 w(u)\,\|g-\tau_u g\|_2^2\,du .$$

**Lemme A.** Pour $g\in L^2$ à support dans $[-a,a]$, avec $|g|_\star<\infty$, on a
$$|W(g)|\le C_a\,|g|_\star^2 .$$

*Preuve.* Le pôle donne au plus $2\cosh(a)\|g\|_1^2\le 4a\cosh(a)\|g\|_2^2$, par Cauchy–Schwarz sur $[-a,a]$. Le terme en $c_0$ donne $|c_0|\,\|g\|_2^2$. La partie archimédienne sur $]0,1]$ vaut exactement $\tfrac12\int_0^1 w\,\|g-\tau_ug\|_2^2$. Sur $[1,\infty[$, elle est au plus $2\|g\|_2^2\int_1^\infty w$. Les atomes sont en nombre fini, car $\ln n\le2a$ pour les $n$ utiles, et l'atome $n$ contribue au plus $\tfrac{2\Lambda(n)}{\sqrt n}\|g\|_2^2$. $\square$

**Lemme B.** Soit $\psi\in C^1$ à support compact dans $]-a,a[$. Soit $P_h$ la projection orthogonale de $L^2$ sur les fonctions constantes sur chaque cellule $[ih,(i+1)h[$, c'est-à-dire la moyenne sur chaque cellule. Soit $e=P_h\psi-\psi$. Alors
$$|e|_\star^2=O\big(h^2\log(1/h)\big).$$

*Preuve.*
- On a $\|e\|_\infty\le h\|\psi'\|_\infty$, donc $\|e\|_2^2\le 2a\|\psi'\|_\infty^2\,h^2$.
- Soit $0<u\le h$. La fonction $P_h\psi$ présente des sauts d'amplitude au plus $h\|\psi'\|_\infty$ en au plus $2a/h+2$ nœuds. Les bandes de largeur $u$ ne se recouvrent pas. Donc $\|P_h\psi-\tau_uP_h\psi\|_2^2\le C\,h\,u$.
- Avec $\|\psi-\tau_u\psi\|_2\le u\|\psi'\|_2$, on obtient $\|e-\tau_ue\|_2^2\le C(hu+u^2)$.
- Soit $h<u\le1$. Alors $\|e-\tau_ue\|_2^2\le4\|e\|_2^2\le Ch^2$.
- Comme $w(u)\le e^{1/2}/u$ sur $]0,1]$ (car $\sinh u\ge u$), on a
$$\int_0^h\frac Cu(hu+u^2)\,du+\int_h^1\frac Cu\,h^2\,du=O\big(h^2\log(1/h)\big). \qquad\square$$

On note $\Pi_h f$ l'interpolée nodale de $f$ dans $V_{h,a}$. Sur chaque cellule, la pente de $\Pi_hf$ est la moyenne de $f'$. Donc
$$(\Pi_hf)'=P_h(f') .$$

**Lemme 3.3 (de l'article, côté dérivées).** Pour $f\in C^2$ à support compact dans $]-a,a[$,
$$W\big((\Pi_hf)'-f'\big)=O\big(h^2\log(1/h)\big).$$

*Preuve.* Soit $g=P_hf'-f'$, qui est égal à $(\Pi_hf)'-f'$. On applique le Lemme A à $g$, avec $\psi=f'$ dans le Lemme B. Comme $f'$ est $C^1$ à support dans $]-a,a[$, le Lemme B s'applique et donne $|g|_\star^2=O(h^2\log(1/h))$. $\square$

**Lemme 4.1 (côté $M$).** Pour $f\in C^2$ à support compact dans $]-a,a[$,
$$W(\Pi_hf-f)=O(h^2).$$

*Preuve.* Soit $g=\Pi_hf-f$. L'erreur d'interpolation donne $\|g\|_\infty\le h^2\|f''\|_\infty/8$. Par ailleurs $g'=P_hf'-f'$ vérifie $\|g'\|_\infty\le h\|f''\|_\infty$, donc $\|g'\|_2\le C h$. Ainsi
$$\|g-\tau_ug\|_2\le u\,\|g'\|_2\le C\,u\,h ,$$
et $\|g\|_2^2=O(h^4)$. Par le Lemme A,
$$|W(g)|\le C_a\Big(O(h^4)+\int_0^1 w(u)\,C^2u^2h^2\,du\Big)=O(h^2). \qquad\square$$

**Lemme 4.2.** Soit $S$ un espace de dimension finie formé de fonctions $C^2$ à support dans $]-a,a[$. Par Cauchy–Schwarz (Lemme 0.2), on a, uniformément sur la sphère unité de $S$,
$$B(\Pi_hu,\Pi_hv)\to B(u,v),\qquad B\big((\Pi_hu)',(\Pi_hv)'\big)\to B(u',v') .$$

*Preuve.* Pour $u\in S$ fixé, $\Pi_hu-u$ tend vers $0$ en norme $|\cdot|_\star$, par les Lemmes 4.1 et 3.3 et par le Lemme A. La forme $B$ est bilinéaire et continue pour $|\cdot|_\star$ par le Lemme A. Comme $S$ est de dimension finie, la convergence est uniforme sur la sphère. $\square$

---

## 5. Théorème 3.2 (convergence le long de suites emboîtées)

**Théorème 3.2 (F1).** Soit $(V_{h_n,a_n})$ une suite emboîtée, avec $h_n\to0$ et $a_n\to\infty$. Pour tout $k\ge1$,
$$\omega_{2k-1}(h_n,a_n)\ \downarrow\ \gamma_k,\qquad \omega_{2k}(h_n,a_n)\ \downarrow\ \gamma_k .$$

**La limite à fenêtre fixe ne convient pas.** La preuve ne passe pas par une limite $\lambda_k(a)$ à fenêtre fixe. Elle utilise des fonctions tests dont le support grandit. Le Théorème 3.4 montre qu'une fenêtre fixe ne suffit pas.

*Preuve.*

**Étape 1 (les bosses).** Soit $\rho\in C_c^\infty(]-1,1[)$ réelle, paire, $\rho\ge0$, $\rho\ne0$. Alors $\hat\rho(0)=\int\rho>0$, et $\hat\rho$ décroît plus vite que toute puissance.

Pour $1\le j\le k$, on pose, à l'échelle $b$,
$$c_j(x)=\cos(\gamma_jx)\,\rho(x/b),\qquad s_j(x)=\sin(\gamma_jx)\,\rho(x/b).$$
Soit $S_b$ leur espace engendré. Pour $f=\sum_j(\alpha_jc_j+\beta_js_j)$, on a
$$\hat f(\pm\gamma_l)=\frac b2\,\hat\rho(0)\,(\alpha_l\mp i\beta_l)+O(b^{1-N})\quad\text{pour tout }N .$$
Il en découle
$$\sum_\gamma m_\gamma|\hat f(\gamma)|^2\ \ge\ \frac{b^2}{2}\hat\rho(0)^2\sum_l(\alpha_l^2+\beta_l^2)-O(b^{2-N}).$$
Pour $b$ grand, $\dim S_b=2k$.

Pour $|\gamma|>\gamma_k$, la distance de $\gamma$ aux $\pm\gamma_j$ ($j\le k$) est au moins $\max(\gamma_{k+1}-\gamma_k,\ |\gamma|-\gamma_k)$. Donc
$$\sum_\gamma m_\gamma(\gamma^2-\gamma_k^2)_+|\hat f(\gamma)|^2=O\big(b^{2-2N}\big)\sum(\alpha_l^2+\beta_l^2).$$
La somme converge par (F3). Ainsi
$$\max_{S_b\setminus\{0\}}R\ \le\ \gamma_k^2+O(b^{-2N}).$$
Pour le justifier : par le Lemme 0.2, appliqué à $f$ et à $f'$,
$$R(f)\le\gamma_k^2+\frac{\sum_\gamma m_\gamma(\gamma^2-\gamma_k^2)_+|\hat f(\gamma)|^2}{\sum_\gamma m_\gamma|\hat f(\gamma)|^2}.$$

**Étape 2 (approximation).** Soit $\varepsilon>0$. On choisit $b$ tel que $\max_{S_b}R\le\gamma_k^2+\varepsilon/2$. Pour $n$ grand, $a_n\ge b+1$, donc $\Pi_{h_n}S_b\subset V_{h_n,a_n}$. Par le Lemme 4.2, $R(\Pi_{h_n}f)\to R(f)$ uniformément sur la sphère de $S_b$, et le dénominateur reste minoré. Donc $\dim\Pi_{h_n}S_b=2k$ pour $n$ grand, et
$$\max_{\Pi_{h_n}S_b}R\le\gamma_k^2+\varepsilon .$$
Par le min-max, $\omega_{2k}(h_n,a_n)^2\le\gamma_k^2+\varepsilon$ pour $n$ grand.

**Étape 3 (conclusion).** Par le Théorème 3.1, $\gamma_k\le\omega_{2k-1}\le\omega_{2k}$. Par le Lemme 1.1, les fréquences décroissent le long de la suite emboîtée. Avec l'étape 2, on obtient $\omega_{2k-1},\omega_{2k}\downarrow\gamma_k$. $\square$

**Remarque.** Les étapes 1 et 2 n'utilisent pas l'emboîtement. La convergence vers $\gamma_k$ vaut donc le long de toute suite de couples dyadiques avec $h_n\to0$ et $a_n\to\infty$. L'emboîtement ne sert qu'à la décroissance. Dans un secteur, avec seulement les cosinus ($V^+$) ou seulement les sinus ($V^-$), la même preuve donne $\omega_k^\pm\to\gamma_k$.

---

## 6. Théorème 3.4 (obstruction à fenêtre fixe)

**Théorème 3.4 (F1).** Pour tout $a>0$ et tout $k\ge1$, il existe $c_k(a)>0$ tel que, pour **tout** pas dyadique $h$,
$$\omega_{2k-1}(h,a)^2\ \ge\ \gamma_k^2+c_k(a).$$
En particulier
$$\liminf_{h\to0}\,\omega_{2k-1}(h,a)^2\ \ge\ \gamma_k^2+c_k(a).$$

Il s'agit d'une inégalité uniforme en $h$, et non d'une égalité à une valeur limite.

*Preuve.* Soit $S\subset V_{h,a}$ de dimension $2k-1$. Par la même construction qu'au § 3, il existe $f\ne0$ dans $S$ avec $\hat f(\pm\gamma_j)=0$ pour $j<k$. On pose
$$S_k=m_{\gamma_k}\big(|\hat f(\gamma_k)|^2+|\hat f(-\gamma_k)|^2\big),\qquad S_>=\sum_{|\gamma|>\gamma_k}m_\gamma|\hat f(\gamma)|^2 .$$
Par la décomposition de $\sum m_\gamma(\gamma^2-\gamma_k^2)|\hat f|^2$ sur $|\gamma|>\gamma_k$, on a $\gamma^2-\gamma_k^2\ge\gamma_{k+1}^2-\gamma_k^2$ pour ces $\gamma$. Donc
$$R(f)-\gamma_k^2\ \ge\ \frac{(\gamma_{k+1}^2-\gamma_k^2)\,S_>}{S_k+S_>}. \tag{6.1}$$

**Extraction d'un ensemble d'échantillonnage.** On pose $\delta=\pi/(2a)$.

Par le Lemme 0.1 avec $\eta=\delta/2$, il existe $t_0>\gamma_k+\delta$ tel que tout intervalle de longueur $\delta/2$ au-delà de $t_0$ contienne une ordonnée.

Pour chaque $m\in\mathbb Z$ avec $|m|\delta\ge t_0+\delta$, on choisit une ordonnée $\lambda_m\in[m\delta-\delta/4,\ m\delta+\delta/4]$. Pour $m<0$, on utilise la symétrie de $Z$.

L'ensemble $\Lambda'=\{\lambda_m\}$ est uniformément discret : deux points distincts sont à distance au moins $\delta/2$. Sa densité inférieure de Beurling est $1/\delta=2a/\pi$. Les points manquants près de $0$ forment un intervalle de longueur fixe, et ils ne changent pas la densité.

Par (F4), $\Lambda'$ est un ensemble d'échantillonnage pour l'espace de Paley–Wiener des transformées de Fourier des fonctions de $L^2$ à support dans $[-a,a]$. Comme la densité $2a/\pi$ dépasse $a/\pi$, on a, pour une constante $C_a$,
$$\|f\|_2^2\ \le\ C_a\sum_{\lambda\in\Lambda'}|\hat f(\lambda)|^2\ \le\ C_a\,S_> .\tag{6.2}$$
La dernière inégalité vient de ce que les $\lambda\in\Lambda'$ sont de module $>\gamma_k$, et de ce que chaque $\lambda$ est compté dans $S_>$ avec multiplicité au moins $1$.

**Contrôle de $S_k$.** On a $|\hat f(\gamma)|\le\|f\|_1\le\sqrt{2a}\,\|f\|_2$. Donc
$$S_k\le 2\,m_{\gamma_k}\,\|f\|_1^2\le 4a\,m_{\gamma_k}\,\|f\|_2^2\le 4a\,m_{\gamma_k}\,C_a\,S_> ,$$
par (6.2). La multiplicité $m_{\gamma_k}$ est finie.

**Conclusion.** En reportant dans (6.1),
$$R(f)-\gamma_k^2\ \ge\ \frac{\gamma_{k+1}^2-\gamma_k^2}{1+4a\,m_{\gamma_k}C_a}=:c_k(a)>0 .$$
Cette constante ne dépend ni de $f$ ni de $h$. Le min-max donne $\omega_{2k-1}(h,a)^2\ge\gamma_k^2+c_k(a)$ pour tout $h$. $\square$

**Conséquence.** À fenêtre fixe, le raffinement seul ne suffit pas à atteindre $\gamma_k$. La fenêtre doit grandir. Les deux limites, $h\to0$ et $a\to\infty$, sont nécessaires ensemble, et le Théorème 3.2 les réunit.

---

## 7. Correspondance avec les hypothèses nommées de l'article (§ 2.3)

RH et le reste de Littlewood ne sont pas dans Mathlib, et le Lemme 3.3 est le nôtre : la formalisation Lean les nomme donc comme trois hypothèses explicites, qui sont ici :

- l'hypothèse de Riemann, qui est le théorème [Alp] ;
- la formule de Riemann–von Mangoldt avec le reste de Littlewood, qui est (F3) [Tit, Th. 14.13] ;
- la forme qualitative du Lemme 3.3 de l'article, démontrée au § 4 ci-dessus.

La formalisation Lean de l'article (§ 8) porte la borne (Théorème 3.1) et la convergence (Théorème 3.2). Le Théorème 3.4 et la remarque du § 5 sont démontrés ici sur papier seulement.

---

## Références

- **[Alp]** L. Alpöge, démonstration de l'hypothèse de Riemann, novembre 2026 [à vérifier].
- **[Wei]** A. Weil, « Sur les "formules explicites" de la théorie des nombres premiers », Comm. Sém. Math. Univ. Lund, tome supplémentaire (1952), 252–265 [à vérifier].
- **[Tit]** E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2ᵉ éd., revue par D. R. Heath-Brown, Clarendon Press, 1986 (Théorème 14.13).
- **[Lit]** J. E. Littlewood, « On the zeros of the Riemann zeta-function », *Proc. Cambridge Philos. Soc.* 22 (1924), 295–318.
- **[Beu]** A. Beurling, *The Collected Works of Arne Beurling*, vol. 2, Birkhäuser, 1989, 341–365.
- **[Lan]** H. J. Landau, « Necessary density conditions for sampling and interpolation of certain entire functions », *Acta Math.* 117 (1967), 37–52.
