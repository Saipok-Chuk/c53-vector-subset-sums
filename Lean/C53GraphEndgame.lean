import C53ForkClosure
import C53GraphArcs

/-! Final scalar contradictions of the path, bull, leaves and tail
branches, stated with their geometric output conditions visible. This
is not a proof that a maximizer necessarily satisfies those conditions. -/
noncomputable section
namespace C53GraphEndgame

/-- Both path and bull at a unit center: the actual sum of second
length derivatives is positive. -/
theorem unit_center_impossible (p q u v P Q : ℝ)
    (hp : 0<p) (hq : 0<q) (hpu : p^2<v) (hqu : q^2<u)
    (hP : 4*p^3*P=v^2-p^4) (hQ : 4*q^3*Q=u^2-q^4)
    (hmax : P+Q≤0) : False := by
  have h := C53Closure.p5_unit_centre_positive p q u v hp hq hpu hqu
  have he : 4*p^3*q^3*(P+Q)=(v^2-p^4)*q^3+(u^2-q^4)*p^3 := by
    calc
      _ = (4*p^3*P)*q^3+(4*q^3*Q)*p^3 := by ring
      _ = _ := by rw [hP,hQ]
  have hn := mul_nonpos_of_nonneg_of_nonpos (show 0≤4*p^3*q^3 by positivity) hmax
  linarith only [h,he,hn]

/-- The two compatibility equations in the asymmetric path and bull
branches imply the reduced comparison after eliminating m/e. -/
theorem eliminate_asymmetry (p q J S L C K t e m : ℝ)
    (hS : 0<S) (hL : 0<L) (hK : 0<K) (ht : 0<t) (he : e≠0)
    (h1 : 4*m*K=e*C)
    (h2 : 4*p*q*J*e/S=C*m+e*L^2/t) :
    (4*p*q/L^2)*J/S=1/t+(C/L)^2/(4*K) := by
  have hm : m=e*C/(4*K) := (eq_div_iff (show 4*K≠0 by positivity)).2 (by nlinarith only [h1])
  rw [hm] at h2
  have heq : e*((4*p*q*J/S)-(C^2/(4*K)+L^2/t))=0 := by
    calc
      _ = 4*p*q*J*e/S-(C*(e*C/(4*K))+e*L^2/t) := by ring
      _ = 0 := sub_eq_zero.mpr h2
  have hh := (mul_eq_zero.mp heq).resolve_left he
  have hbase : 4*p*q*J/S=C^2/(4*K)+L^2/t := by linarith only [hh]
  calc
    _ = (4*p*q*J/S)/L^2 := by ring
    _ = _ := by rw [hbase]; field_simp [hL.ne',hK.ne',ht.ne'] <;> ring

/-- All remaining scalar bounds of the asymmetric path branch, together
with its actual compatibility equations, give a contradiction. -/
theorem path_asymmetric_end (p q J S L C K t e m : ℝ)
    (hS : 1331/4000<S) (hL : 0<L) (hK : 0<K) (hK' : K<17/150)
    (ht : 0<t) (ht' : t<1) (he : e≠0) (hJ : 0<J) (hJ' : J<1)
    (hC : 1<C/L) (hA : 4*p*q/L^2≤1)
    (h1 : 4*m*K=e*C) (h2 : 4*p*q*J*e/S=C*m+e*L^2/t) : False := by
  exact C53Closure.k1_asymmetric_incompatible (4*p*q/L^2) J S t (C/L) K hA hJ hJ' hS ht ht' hC hK hK'
    (eliminate_asymmetry p q J S L C K t e m (by linarith) hL hK ht he h1 h2)

theorem bull_asymmetric_end (p q J S L C K t e m : ℝ)
    (hS : 1331/4000<S) (hL : 0<L) (hK : 0<K) (hK' : K<1/6)
    (ht : 0<t) (ht' : t<1) (he : e≠0) (hJ : 0<J) (hJ' : J<3/4)
    (hC : 1<C/L) (hA : 4*p*q/L^2≤1)
    (h1 : 4*m*K=e*C) (h2 : 4*p*q*J*e/S=C*m+e*L^2/t) : False := by
  exact C53Closure.bull_asymmetric_incompatible (4*p*q/L^2) J S t (C/L) K hA hJ hJ' hS ht ht' hC hK hK'
    (eliminate_asymmetry p q J S L C K t e m (by linarith) hL hK ht he h1 h2)

/-- Tail trace, now including all four nonnegative squared-projection
terms. A maximum on a feasible sphere would require trace≤0. -/
theorem tail_trace_end (p s t θ R1 R2 R3 R4 : ℝ)
    (hp : 0≤p) (hs : 0<s) (ht : 0<t) (hθ : 0<θ)
    (h1 : 0≤R1) (h2 : 0≤R2) (h3 : 0≤R3) (h4 : 0≤R4)
    (hmax : θ*((p+s)*(p+t)+(1+s)*(1+t)+(1+s)*(p+s)+t*(1+p+s+t))-2*θ*(s*t-p)
        +R1+R2+R3+R4≤0) : False := by
  have h := C53GraphGeometry.tail_trace p s t θ hp hs ht hθ
  linarith only [h,h1,h2,h3,h4,hmax]

/-- Leaves: the asymmetric branch gives a negative derivative in the
increasing squared-radius direction. -/
theorem leaves_derivative_asym (k t c e f' : ℝ) (hk : 0<k) (hk1 : k<1)
    (ht : 0≤t) (htk : t≤k) (hc : 0<c) (he : 0<e)
    (hsq : (e/c)^2=4+3*k-5*k^2+4*k*t)
    (hder : f'≤ -(1-t)/(c*(1-k*t))+1/e) : f'<0 := by
  have ht1 : 0<1-t := by linarith
  have hkt : 0<1-k*t := by
    have h := mul_nonneg (sub_nonneg.mpr hk1.le) ht
    nlinarith only [h,ht1]
  have h := C53GraphGeometry.leaves_strict_comparison k t hk hk1 ht htk
  rw [← hsq] at h
  have hratio : (1-k*t)/(1-t)<e/c := by
    by_contra! hn
    have hh := mul_nonneg (sub_nonneg.mpr hn) (show 0≤(1-k*t)/(1-t)+e/c by positivity)
    nlinarith only [hh,h]
  have hcross := (div_lt_div_iff₀ ht1 hc).1 hratio
  have hden : 0<c*(1-k*t) := mul_pos hc hkt
  have hneg : 1/e<(1-t)/(c*(1-k*t)) := (div_lt_div_iff₀ he hden).2 (by nlinarith only [hcross])
  rw [neg_div] at hder
  linarith only [hder,hneg]

/-- The symmetric leaves branch needs only e>L. -/
theorem leaves_derivative_sym (L e f' : ℝ) (hL : 0<L) (he : L<e)
    (hder : f'≤ -1/L+1/e) : f'<0 := by
  have h := (div_lt_div_iff₀ (hL.trans he) hL).2 (show 1*L<1*e by linarith)
  rw [neg_div] at hder
  linarith only [hder,h]

#print axioms unit_center_impossible
#print axioms path_asymmetric_end
#print axioms bull_asymmetric_end
#print axioms tail_trace_end
#print axioms leaves_derivative_asym
end C53GraphEndgame
