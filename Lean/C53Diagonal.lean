import C53Calculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A different proof of the scalar diagonal comparison (paper Lemma 7).
Four exact Bernstein certificates cover 0 ≤ a ≤ 71/100. For larger a,
use the supporting affine inequality for sqrt, with strictly negative
slope in u. No mixed-partial derivative estimates are required. -/
noncomputable section
namespace C53Diagonal

def H (a u : ℝ) : ℝ :=
  2 * Real.sqrt (1-a*u) + Real.sqrt (1+(a+2)*u) +
    a * Real.sqrt ((1+2*a*u)/(4-a^2))

def B : ℝ := 183/50

def upper (a u t s q : ℝ) : ℝ :=
  t+(1-a*u)/t + (1+(a+2)*u)/(2*s)+s/2 +
    a*q/2 + a*(1+2*a*u)/(2*q*(4-a^2))

def gap (a u t s q : ℝ) : ℝ :=
  (4-a^2)*(B-t-(1-a*u)/t-(1+(a+2)*u)/(2*s)-s/2-a*q/2) -
    a*(1+2*a*u)/(2*q)

private theorem sqrt_upper (x t : ℝ) (hx : 0≤x) (ht : 0<t) :
    Real.sqrt x ≤ (x+t^2)/(2*t) := by
  apply (le_div_iff₀ (show 0<2*t by positivity)).2
  nlinarith only [Real.sq_sqrt hx, sq_nonneg (Real.sqrt x-t)]

private theorem sq_le_of_le {x y : ℝ} (hx : 0≤x) (h : x≤y) : x^2≤y^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤y+x by linarith)]

private theorem sqrt_le_of_sq {x t : ℝ} (hx : 0≤x) (ht : 0≤t) (h : x≤t^2) :
    Real.sqrt x≤t := by
  by_contra! hn
  have hh := mul_pos (sub_pos.mpr hn) (show 0<Real.sqrt x+t by linarith)
  nlinarith only [hh,Real.sq_sqrt hx,h]

private theorem sqrt_lt_of_sq {x t : ℝ} (ht : 0≤t) (h : t^2<x) : t<Real.sqrt x := by
  have hx : 0≤x := by linarith [sq_nonneg t]
  by_contra! hn
  have hh := sq_le_of_le (Real.sqrt_nonneg x) hn
  nlinarith only [hh,Real.sq_sqrt hx,h]

private theorem domain_facts (a u : ℝ) (ha : 0≤a) (ha1 : a≤1)
    (hau : a≤u) (hu : u≤1/(2-a)) :
    0≤u ∧ u≤1 ∧ 0<4-a^2 ∧ 0≤1-a*u ∧ 0<1+(a+2)*u ∧ 0<1+2*a*u := by
  have hden : 0<2-a := by linarith
  have huu : u≤1 := hu.trans ((div_le_iff₀ hden).2 (by linarith))
  have hu0 : 0≤u := ha.trans hau
  have hsq := sq_le_of_le ha ha1
  have hm := mul_le_mul_of_nonneg_right ha1 hu0
  refine ⟨hu0,huu,by nlinarith only [hsq],by linarith only [hm,huu],?_,?_⟩
  · have hp := mul_nonneg (show 0≤a+2 by linarith) hu0
    linarith
  · have hp := mul_nonneg ha hu0
    linarith

private theorem H_le_upper (a u t s q : ℝ) (ha : 0≤a) (ha1 : a≤1)
    (hau : a≤u) (hu : u≤1/(2-a)) (ht : 0<t) (hs : 0<s) (hq : 0<q) :
    H a u ≤ upper a u t s q := by
  obtain ⟨_,_,hd,hx,hy,hz⟩ := domain_facts a u ha ha1 hau hu
  have h1 := sqrt_upper (1-a*u) t hx ht
  have h2 := sqrt_upper (1+(a+2)*u) s hy.le hs
  have h3 := mul_le_mul_of_nonneg_left (sqrt_upper ((1+2*a*u)/(4-a^2)) q (div_nonneg hz.le hd.le) hq) ha
  have e1 : 2*((1-a*u+t^2)/(2*t))=t+(1-a*u)/t := by field_simp [ne_of_gt ht] <;> ring
  have e2 : (1+(a+2)*u+s^2)/(2*s)=(1+(a+2)*u)/(2*s)+s/2 := by field_simp [ne_of_gt hs] <;> ring
  have e3 : a*((((1+2*a*u)/(4-a^2))+q^2)/(2*q))=a*q/2+a*(1+2*a*u)/(2*q*(4-a^2)) := by
    field_simp [ne_of_gt hq,ne_of_gt hd] <;> ring
  unfold H upper
  nlinarith only [h1,h2,h3,e1,e2,e3]

private theorem gap_affine (a u t s q : ℝ) :
    gap a u t s q = gap a 0 t s q +
      u*((4-a^2)*(a/t-(a+2)/(2*s))-2*a^2/(2*q)) := by
  unfold gap; ring

private theorem gap_between (a u t s q : ℝ) (hau : a≤u) (hu : u≤1/(2-a))
    (ha : a≤1) (hl : 0<gap a a t s q)
    (hr : 0<(2-a)*gap a (1/(2-a)) t s q) : 0<gap a u t s q := by
  have hd : 0<2-a := by linarith
  have hr' : 0<gap a (1/(2-a)) t s q := by
    by_contra! hn
    exact (not_le_of_gt hr) (mul_nonpos_of_nonneg_of_nonpos hd.le hn)
  let m := (4-a^2)*(a/t-(a+2)/(2*s))-2*a^2/(2*q)
  have h0 : gap a u t s q = gap a 0 t s q + u*m := gap_affine a u t s q
  have h1 : gap a a t s q = gap a 0 t s q + a*m := gap_affine a a t s q
  have h2 : gap a (1/(2-a)) t s q = gap a 0 t s q + (1/(2-a))*m := gap_affine a _ t s q
  by_cases hm : 0≤m
  · linarith only [h0,h1,hl,mul_le_mul_of_nonneg_right hau hm]
  · linarith only [h0,h2,hr',mul_le_mul_of_nonpos_right hu (le_of_lt (lt_of_not_ge hm))]

private theorem H_lt_of_gap (a u t s q : ℝ) (ha : 0≤a) (ha1 : a≤1)
    (hau : a≤u) (hu : u≤1/(2-a)) (ht : 0<t) (hs : 0<s) (hq : 0<q)
    (hg : 0<gap a u t s q) : H a u < B := by
  obtain ⟨_,_,hd,_,_,_⟩ := domain_facts a u ha ha1 hau hu
  have he : gap a u t s q = (4-a^2)*(B-upper a u t s q) := by
    unfold gap upper
    field_simp [ne_of_gt ht,ne_of_gt hs,ne_of_gt hq,ne_of_gt hd] <;> ring
  have hh : upper a u t s q < B := by
    by_contra! hn
    rw [he] at hg
    exact (not_le_of_gt hg) (mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr hn))
  exact lt_of_le_of_lt (H_le_upper a u t s q ha ha1 hau hu ht hs hq) hh

private theorem cert_0_left (a : ℝ) (hl : (0:ℝ)≤a) (hr : a≤(71/200:ℝ)) :
    0<gap a a (19/20:ℝ) (1481/1000:ℝ) (549/1000:ℝ) := by
  have h₁ : 0≤a-(0:ℝ) := by linarith
  have h₂ : 0≤(71/200:ℝ)-a := by linarith
  have he : gap a a (19/20:ℝ) (1481/1000:ℝ) (549/1000:ℝ) = 1/1000 +
    (104273444800000/715059291659:ℝ) * (a-(0:ℝ))^0 * ((71/200:ℝ)-a)^4 +
    (187659221349296000/392567551120791:ℝ) * (a-(0:ℝ))^1 * ((71/200:ℝ)-a)^3 +
    (75535237498074740/130855850373597:ℝ) * (a-(0:ℝ))^2 * ((71/200:ℝ)-a)^2 +
    (1182542168358242629/3925675511207910:ℝ) * (a-(0:ℝ))^3 * ((71/200:ℝ)-a)^1 +
    (72603033722572543/1308558503735970:ℝ) * (a-(0:ℝ))^4 * ((71/200:ℝ)-a)^0 := by
    unfold gap B
    ring
  rw [he]
  positivity

private theorem cert_0_right (a : ℝ) (hl : (0:ℝ)≤a) (hr : a≤(71/200:ℝ)) :
    0<(2-a)*gap a (1/(2-a)) (19/20:ℝ) (1481/1000:ℝ) (549/1000:ℝ) := by
  have h₁ : 0≤a-(0:ℝ) := by linarith
  have h₂ : 0≤(71/200:ℝ)-a := by linarith
  have he : (2-a)*gap a (1/(2-a)) (19/20:ℝ) (1481/1000:ℝ) (549/1000:ℝ) = 1/1000 +
    (86991912000000/715059291659:ℝ) * (a-(0:ℝ))^0 * ((71/200:ℝ)-a)^4 +
    (160547267584048000/392567551120791:ℝ) * (a-(0:ℝ))^1 * ((71/200:ℝ)-a)^3 +
    (194168265951800360/392567551120791:ℝ) * (a-(0:ℝ))^2 * ((71/200:ℝ)-a)^2 +
    (847160786517403/3387122960490:ℝ) * (a-(0:ℝ))^3 * ((71/200:ℝ)-a)^1 +
    (11132411539221327047/261711700747194000:ℝ) * (a-(0:ℝ))^4 * ((71/200:ℝ)-a)^0 := by
    unfold gap B
    have hd : 2-a ≠ 0 := by linarith
    field_simp [hd] <;> ring
  rw [he]
  positivity

private theorem cert_1_left (a : ℝ) (hl : (71/200:ℝ)≤a) (hr : a≤(213/400:ℝ)) :
    0<gap a a (169/200:ℝ) (1603/1000:ℝ) (643/1000:ℝ) := by
  have h₁ : 0≤a-(71/200:ℝ) := by linarith
  have h₂ : 0≤(213/400:ℝ)-a := by linarith
  have he : gap a a (169/200:ℝ) (1603/1000:ℝ) (643/1000:ℝ) = 1/1000 +
    (2503913549365641112/3161815754414915:ℝ) * (a-(71/200:ℝ))^0 * ((213/400:ℝ)-a)^4 +
    (58876723559923976412/22132710280904405:ℝ) * (a-(71/200:ℝ))^1 * ((213/400:ℝ)-a)^3 +
    (14526300792829785194/4426542056180881:ℝ) * (a-(71/200:ℝ))^2 * ((213/400:ℝ)-a)^2 +
    (38512057701061502213/22132710280904405:ℝ) * (a-(71/200:ℝ))^3 * ((213/400:ℝ)-a)^1 +
    (7210593422579683371/22132710280904405:ℝ) * (a-(71/200:ℝ))^4 * ((213/400:ℝ)-a)^0 := by
    unfold gap B
    ring
  rw [he]
  positivity

private theorem cert_1_right (a : ℝ) (hl : (71/200:ℝ)≤a) (hr : a≤(213/400:ℝ)) :
    0<(2-a)*gap a (1/(2-a)) (169/200:ℝ) (1603/1000:ℝ) (643/1000:ℝ) := by
  have h₁ : 0≤a-(71/200:ℝ) := by linarith
  have h₂ : 0≤(213/400:ℝ)-a := by linarith
  have he : (2-a)*gap a (1/(2-a)) (169/200:ℝ) (1603/1000:ℝ) (643/1000:ℝ) = 1/1000 +
    (56176542238407851731/79045393860372875:ℝ) * (a-(71/200:ℝ))^0 * ((213/400:ℝ)-a)^4 +
    (1316319830009439378402/553317757022610125:ℝ) * (a-(71/200:ℝ))^1 * ((213/400:ℝ)-a)^3 +
    (3184754274184503188459/1106635514045220250:ℝ) * (a-(71/200:ℝ))^2 * ((213/400:ℝ)-a)^2 +
    (230919346078477990587/158090787720745750:ℝ) * (a-(71/200:ℝ))^3 * ((213/400:ℝ)-a)^1 +
    (2219947469825968319277/8853084112361762000:ℝ) * (a-(71/200:ℝ))^4 * ((213/400:ℝ)-a)^0 := by
    unfold gap B
    have hd : 2-a ≠ 0 := by linarith
    field_simp [hd] <;> ring
  rw [he]
  positivity

private theorem cert_2_left (a : ℝ) (hl : (213/400:ℝ)≤a) (hr : a≤(497/800:ℝ)) :
    0<gap a a (771/1000:ℝ) (1677/1000:ℝ) (703/1000:ℝ) := by
  have h₁ : 0≤a-(213/400:ℝ) := by linarith
  have h₂ : 0≤(497/800:ℝ)-a := by linarith
  have he : gap a a (771/1000:ℝ) (1677/1000:ℝ) (703/1000:ℝ) = 1/1000 +
    (170401178909801580752/38496824763519135:ℝ) * (a-(213/400:ℝ))^0 * ((497/800:ℝ)-a)^4 +
    (585821011591334744584/38496824763519135:ℝ) * (a-(213/400:ℝ))^1 * ((497/800:ℝ)-a)^3 +
    (740346374474845768036/38496824763519135:ℝ) * (a-(213/400:ℝ))^2 * ((497/800:ℝ)-a)^2 +
    (80741131431174752110/7699364952703827:ℝ) * (a-(213/400:ℝ))^3 * ((497/800:ℝ)-a)^1 +
    (26246887405428116282/12832274921173045:ℝ) * (a-(213/400:ℝ))^4 * ((497/800:ℝ)-a)^0 := by
    unfold gap B
    ring
  rw [he]
  positivity

private theorem cert_2_right (a : ℝ) (hl : (213/400:ℝ)≤a) (hr : a≤(497/800:ℝ)) :
    0<(2-a)*gap a (1/(2-a)) (771/1000:ℝ) (1677/1000:ℝ) (703/1000:ℝ) := by
  have h₁ : 0≤a-(213/400:ℝ) := by linarith
  have h₂ : 0≤(497/800:ℝ)-a := by linarith
  have he : (2-a)*gap a (1/(2-a)) (771/1000:ℝ) (1677/1000:ℝ) (703/1000:ℝ) = 1/1000 +
    (1359919571648009232113/320806873029326125:ℝ) * (a-(213/400:ℝ))^0 * ((497/800:ℝ)-a)^4 +
    (13934675710158872163382/962420619087978375:ℝ) * (a-(213/400:ℝ))^1 * ((497/800:ℝ)-a)^3 +
    (11553341058044078123379/641613746058652250:ℝ) * (a-(213/400:ℝ))^2 * ((497/800:ℝ)-a)^2 +
    (18337282406934813375451/1924841238175956750:ℝ) * (a-(213/400:ℝ))^3 * ((497/800:ℝ)-a)^1 +
    (9030444377432130908273/5132909968469218000:ℝ) * (a-(213/400:ℝ))^4 * ((497/800:ℝ)-a)^0 := by
    unfold gap B
    have hd : 2-a ≠ 0 := by linarith
    field_simp [hd] <;> ring
  rw [he]
  positivity

private theorem cert_3_left (a : ℝ) (hl : (497/800:ℝ)≤a) (hr : a≤(71/100:ℝ)) :
    0<gap a a (71/100:ℝ) (216/125:ℝ) (187/250:ℝ) := by
  have h₁ : 0≤a-(497/800:ℝ) := by linarith
  have h₂ : 0≤(71/100:ℝ)-a := by linarith
  have he : gap a a (71/100:ℝ) (216/125:ℝ) (187/250:ℝ) = 1/1000 +
    (114953539223408293/80973813272880:ℝ) * (a-(497/800:ℝ))^0 * ((71/100:ℝ)-a)^4 +
    (198841906509078706/45547769965995:ℝ) * (a-(497/800:ℝ))^1 * ((71/100:ℝ)-a)^3 +
    (14204784774525992/3036517997733:ℝ) * (a-(497/800:ℝ))^2 * ((71/100:ℝ)-a)^2 +
    (188755738450816/99232614305:ℝ) * (a-(497/800:ℝ))^3 * ((71/100:ℝ)-a)^1 +
    (285062243327744/1686954443185:ℝ) * (a-(497/800:ℝ))^4 * ((71/100:ℝ)-a)^0 := by
    unfold gap B
    ring
  rw [he]
  positivity

private theorem cert_3_right (a : ℝ) (hl : (497/800:ℝ)≤a) (hr : a≤(71/100:ℝ)) :
    0<(2-a)*gap a (1/(2-a)) (71/100:ℝ) (216/125:ℝ) (187/250:ℝ) := by
  have h₁ : 0≤a-(497/800:ℝ) := by linarith
  have h₂ : 0≤(71/100:ℝ)-a := by linarith
  have he : (2-a)*gap a (1/(2-a)) (71/100:ℝ) (216/125:ℝ) (187/250:ℝ) = 1/1000 +
    (882720527497554643/506086332955500:ℝ) * (a-(497/800:ℝ))^0 * ((71/100:ℝ)-a)^4 +
    (6378116761881600928/1138694249149875:ℝ) * (a-(497/800:ℝ))^1 * ((71/100:ℝ)-a)^3 +
    (7188081075885038048/1138694249149875:ℝ) * (a-(497/800:ℝ))^2 * ((71/100:ℝ)-a)^2 +
    (186740681674855424/66982014655875:ℝ) * (a-(497/800:ℝ))^3 * ((71/100:ℝ)-a)^1 +
    (126026738650141696/379564749716625:ℝ) * (a-(497/800:ℝ))^4 * ((71/100:ℝ)-a)^0 := by
    unfold gap B
    have hd : 2-a ≠ 0 := by linarith
    field_simp [hd] <;> ring
  rw [he]
  positivity

theorem small_parameter_bound (a u : ℝ) (ha : 0≤a) (ha1 : a≤71/100)
    (hau : a≤u) (hu : u≤1/(2-a)) : H a u < B := by
  have hBound : a≤1 := by linarith
  by_cases h0 : a≤(71/200:ℝ)
  · exact H_lt_of_gap a u (19/20:ℝ) (1481/1000:ℝ) (549/1000:ℝ) ha hBound hau hu (by norm_num) (by norm_num) (by norm_num)
      (gap_between a u _ _ _ hau hu hBound (cert_0_left a (by linarith) (by linarith))
        (cert_0_right a (by linarith) (by linarith)))
  by_cases h1 : a≤(213/400:ℝ)
  · exact H_lt_of_gap a u (169/200:ℝ) (1603/1000:ℝ) (643/1000:ℝ) ha hBound hau hu (by norm_num) (by norm_num) (by norm_num)
      (gap_between a u _ _ _ hau hu hBound (cert_1_left a (by linarith) (by linarith))
        (cert_1_right a (by linarith) (by linarith)))
  by_cases h2 : a≤(497/800:ℝ)
  · exact H_lt_of_gap a u (771/1000:ℝ) (1677/1000:ℝ) (703/1000:ℝ) ha hBound hau hu (by norm_num) (by norm_num) (by norm_num)
      (gap_between a u _ _ _ hau hu hBound (cert_2_left a (by linarith) (by linarith))
        (cert_2_right a (by linarith) (by linarith)))
  exact H_lt_of_gap a u (71/100:ℝ) (216/125:ℝ) (187/250:ℝ) ha hBound hau hu (by norm_num) (by norm_num) (by norm_num)
      (gap_between a u _ _ _ hau hu hBound (cert_3_left a (by linarith) (by linarith))
        (cert_3_right a (by linarith) (by linarith)))

private theorem sqrt_support (x y : ℝ) (hx : 0≤x) (hy : 0<y) :
    Real.sqrt x-Real.sqrt y ≤ (x-y)/(2*Real.sqrt y) := by
  have h := sqrt_upper x (Real.sqrt y) hx (Real.sqrt_pos.2 hy)
  apply (le_div_iff₀ (show 0<2*Real.sqrt y by positivity)).2
  nlinarith only [Real.sq_sqrt hy.le,Real.sq_sqrt hx,sq_nonneg (Real.sqrt x-Real.sqrt y)]

/-- For a≥71/100 the diagonal is strictly better than every u>a.
This follows from the tangent inequality, not differentiability. -/
theorem large_parameter_strict (a u : ℝ) (ha : 71/100≤a) (ha1 : a≤1)
    (hau : a<u) (hu : u≤1/(2-a)) : H a u < H a a := by
  have ha0 : 0<a := by linarith
  obtain ⟨hu0,hu1,hd,hx,hy,hz⟩ := domain_facts a u ha0.le ha1 hau.le hu
  have ha' : a<1 := lt_of_lt_of_le hau hu1
  have hsq := sq_le_of_le ha0.le ha1
  have hsq' : 1/2≤a^2 := by
    have hh := sq_le_of_le (by norm_num : (0:ℝ)≤71/100) ha
    nlinarith only [hh]
  have hX : 0<1-a^2 := by nlinarith only [mul_pos (sub_pos.mpr ha') (show 0<1+a by linarith)]
  let t := Real.sqrt (1-a^2)
  let s := a+1
  let q := Real.sqrt ((1+2*a^2)/(4-a^2))
  have ht : 0<t := Real.sqrt_pos.2 hX
  have hs : 0<s := by dsimp [s]; linarith
  have hY : 0<1+(a+2)*a := by positivity
  have hZ : 0<(1+2*a^2)/(4-a^2) := by positivity
  have hq : 0<q := Real.sqrt_pos.2 hZ
  have hs_eq : Real.sqrt (1+(a+2)*a)=s := by
    dsimp [s]
    rw [show 1+(a+2)*a=(a+1)^2 by ring,Real.sqrt_sq_eq_abs,abs_of_pos (by linarith : 0<a+1)]
  have ht_upper : t≤71/100 := by
    apply sqrt_le_of_sq hX.le (by norm_num)
    nlinarith only [hsq']
  have hq2 : q^2=(1+2*a^2)/(4-a^2) := Real.sq_sqrt hZ.le
  have hden_sq : ((4-a^2)*q)^2=(4-a^2)*(1+2*a^2) := by
    rw [mul_pow,hq2]
    field_simp [ne_of_gt hd] <;> ring
  have hden0 : 0<(4-a^2)*q := mul_pos hd hq
  have hden_lower : (13/5:ℝ)≤(4-a^2)*q := by
    by_contra! hn
    have hbad := sq_le_of_le hden0.le hn.le
    have hpoly := mul_nonneg (show 0≤a^2-1/2 by linarith) (show 0≤6-2*a^2 by linarith)
    nlinarith only [hbad,hden_sq,hpoly]
  have h1 : -a/t≤ -a/(71/100) := by
    have hh := mul_le_mul_of_nonneg_left ht_upper (div_nonneg ha0.le (by norm_num : (0:ℝ)≤71/100))
    have he : a/(71/100)*t≤a := by norm_num at hh ⊢; linarith only [hh]
    have h := (le_div_iff₀ ht).2 he
    simpa only [neg_div] using neg_le_neg h
  have h2 : (a+2)/(2*s)≤271/342 := by
    apply (div_le_iff₀ (show 0<2*s by positivity)).2
    dsimp [s]; linarith
  have h3 : a^2/((4-a^2)*q)≤a^2/(13/5) := by
    apply (div_le_iff₀ hden0).2
    have hh := mul_le_mul_of_nonneg_left hden_lower (div_nonneg (sq_nonneg a) (by norm_num : (0:ℝ)≤13/5))
    linarith only [hh]
  have hp := mul_nonneg (sub_nonneg.mpr ha)
    (show 0≤1/(71/100:ℝ)-(a+71/100)/(13/5) by linarith)
  have hcoef : -a/t+(a+2)/(2*s)+a^2/((4-a^2)*q)<0 := by
    nlinarith only [h1,h2,h3,hp]
  have hA := sqrt_support (1-a*u) (1-a^2) hx hX
  have hC := sqrt_support (1+(a+2)*u) (1+(a+2)*a) hy.le hY
  have hE := mul_le_mul_of_nonneg_left
    (sqrt_support ((1+2*a*u)/(4-a^2)) ((1+2*a^2)/(4-a^2)) (div_nonneg hz.le hd.le) hZ) ha0.le
  change Real.sqrt (1-a*u)-t ≤ (1-a*u-(1-a^2))/(2*t) at hA
  rw [hs_eq] at hC
  change a*(Real.sqrt ((1+2*a*u)/(4-a^2))-q) ≤
    a*(((1+2*a*u)/(4-a^2)-(1+2*a^2)/(4-a^2))/(2*q)) at hE
  have he1 : 2*((1-a*u-(1-a^2))/(2*t))=(u-a)*(-a/t) := by
    field_simp [ne_of_gt ht] <;> ring
  have he2 : (1+(a+2)*u-(1+(a+2)*a))/(2*s)=(u-a)*((a+2)/(2*s)) := by ring
  have he3 : a*(((1+2*a*u)/(4-a^2)-(1+2*a^2)/(4-a^2))/(2*q))=
      (u-a)*(a^2/((4-a^2)*q)) := by
    field_simp [ne_of_gt hd,ne_of_gt hq] <;> ring
  rw [he2] at hC
  rw [he3] at hE
  have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr hau) hcoef
  unfold H
  rw [hs_eq, show a*a=a^2 by ring, show 2*a*a=2*a^2 by ring]
  change 2*Real.sqrt (1-a*u)+Real.sqrt (1+(a+2)*u)+a*Real.sqrt ((1+2*a*u)/(4-a^2)) <
    2*t+s+a*q
  nlinarith only [hA,hC,hE,he1,hneg]

/-- The diagonal coincides with the original scalar objective. -/
theorem diagonal_identity (a : ℝ) (ha : 0≤a) (ha1 : a≤1) :
    H a a = C53Scalar.psi (1-a^2) := by
  have hd : 0<4-a^2 := by nlinarith only [sq_le_of_le ha ha1]
  have hq : 0≤(1+2*a^2)/(4-a^2) := by positivity
  have h1 : Real.sqrt (1+(a+2)*a)=a+1 := by
    rw [show 1+(a+2)*a=(a+1)^2 by ring,Real.sqrt_sq_eq_abs,abs_of_nonneg (by linarith : 0≤a+1)]
  have h2 : C53Scalar.f (1-a^2)=a^2*((1+2*a^2)/(4-a^2)) := by
    unfold C53Scalar.f
    have he : 3+(1-a^2)=4-a^2 := by ring
    rw [he]
    ring
  have h3 : Real.sqrt (1-(1-a^2))=a := by
    rw [show 1-(1-a^2)=a^2 by ring,Real.sqrt_sq_eq_abs,abs_of_nonneg ha]
  unfold H C53Scalar.psi
  rw [h1,h2,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq_eq_abs,abs_of_nonneg ha,h3]
  rw [show a*a=a^2 by ring,show 1+2*a*a=1+2*a^2 by ring]
  ring

private theorem threshold : B<C53Scalar.psi (21/50) := by
  have h1 := sqrt_lt_of_sq (x := 21/50) (t := 648/1000) (by norm_num) (by norm_num)
  have h2 := sqrt_lt_of_sq (x := 29/50) (t := 761/1000) (by norm_num) (by norm_num)
  have h3 := sqrt_lt_of_sq (x := C53Scalar.f (21/50)) (t := 605/1000) (by norm_num)
    (by norm_num [C53Scalar.f])
  unfold B C53Scalar.psi
  rw [show (1:ℝ)-21/50=29/50 by norm_num]
  linarith only [h1,h2,h3]

/-- All of the two-variable comparison in Lemma 7, from the already stated
one-variable maximum. In particular, equality forces the diagonal. -/
theorem comparison_from_scalar (r : ℝ) (hm : ∀ s : ℝ, 0≤s → s≤1 → C53Scalar.psi s≤C53Scalar.psi r)
    (heq : ∀ s : ℝ, 0≤s → s≤1 → C53Scalar.psi s=C53Scalar.psi r → s=r)
    (a u : ℝ) (ha : 0≤a) (ha1 : a≤1) (hau : a≤u) (hu : u≤1/(2-a)) :
    H a u≤C53Scalar.psi r ∧ (H a u=C53Scalar.psi r → u=a ∧ 1-a^2=r) := by
  have hM : B<C53Scalar.psi r := threshold.trans_le (hm (21/50) (by norm_num) (by norm_num))
  by_cases hs : a≤71/100
  · have h := (small_parameter_bound a u ha hs hau hu).trans hM
    exact ⟨h.le,fun he => False.elim ((ne_of_lt h) he)⟩
  · have haB : 71/100≤a := le_of_lt (lt_of_not_ge hs)
    have h0 : 0≤1-a^2 := by nlinarith only [sq_le_of_le ha ha1]
    have h1 : 1-a^2≤1 := by nlinarith only [sq_nonneg a]
    have hdiag := hm (1-a^2) h0 h1
    rw [← diagonal_identity a ha ha1] at hdiag
    rcases lt_or_eq_of_le hau with hlt|he
    · have h := (large_parameter_strict a u haB ha1 hlt hu).trans_le hdiag
      exact ⟨h.le,fun he => False.elim ((ne_of_lt h) he)⟩
    · subst u
      exact ⟨hdiag,fun hh => ⟨rfl,heq _ h0 h1 (by rw [← diagonal_identity a ha ha1]; exact hh)⟩⟩

/-- Lemma 7 with the scalar optimizer supplied by Lemma 4, not by a new axiom. -/
theorem diagonal_maximum : ∃ r : ℝ, 2/5<r ∧ r<1/2 ∧
    ∀ a u : ℝ, 0≤a → a≤1 → a≤u → u≤1/(2-a) →
      H a u≤C53Scalar.psi r ∧ (H a u=C53Scalar.psi r → u=a ∧ 1-a^2=r) := by
  obtain ⟨r,hl,hr,hm,he⟩ := C53Calculus.unique_scalar_maximum
  exact ⟨r,hl,hr,fun a u ha ha1 hau hu => comparison_from_scalar r hm he a u ha ha1 hau hu⟩

#print axioms diagonal_identity
#print axioms small_parameter_bound
#print axioms large_parameter_strict
#print axioms diagonal_maximum
/-- Attainment and the converse equality characterization of Lemma 7. -/
theorem diagonal_maximum_full : ∃ r : ℝ, 2/5<r ∧ r<1/2 ∧
    (∃ a u : ℝ, 0≤a ∧ a≤1 ∧ a≤u ∧ u≤1/(2-a) ∧ H a u=C53Scalar.psi r) ∧
    ∀ a u : ℝ, 0≤a → a≤1 → a≤u → u≤1/(2-a) →
      H a u≤C53Scalar.psi r ∧ (H a u=C53Scalar.psi r ↔ u=a ∧ 1-a^2=r) := by
  obtain ⟨r,hl,hr,hm⟩ := diagonal_maximum
  let a := Real.sqrt (1-r)
  have h0 : 0≤a := Real.sqrt_nonneg _
  have hs : a^2=1-r := Real.sq_sqrt (by linarith)
  have ha : a≤1 := sqrt_le_of_sq (by linarith) (by norm_num) (by linarith)
  have hU : a≤1/(2-a) := (le_div_iff₀ (show 0<2-a by linarith)).2 (by nlinarith [sq_nonneg (1-a)])
  have hdiag := diagonal_identity a h0 ha
  have hR : 1-a^2=r := by linarith only [hs]
  refine ⟨r,hl,hr,⟨a,a,h0,ha,le_rfl,hU,by rw [hdiag,hR]⟩,?_⟩
  intro x u hx hx1 hxu hu
  obtain ⟨hbound,hnecessary⟩ := hm x u hx hx1 hxu hu
  refine ⟨hbound,⟨hnecessary,?_⟩⟩
  rintro ⟨heq,h⟩
  subst u
  rw [diagonal_identity x hx hx1,h]

#print axioms diagonal_maximum_full
end C53Diagonal
