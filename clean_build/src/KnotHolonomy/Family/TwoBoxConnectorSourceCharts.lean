import KnotHolonomy.Family.TwoBoxConnectorJetData
import KnotHolonomy.Geometry.RegularArcClock
import KnotHolonomy.Unknotting.DiagramEquivalence.helperArcGluing
import KnotHolonomy.Unknotting.DiagramEquivalence.TripleSourceArcs
import KnotHolonomy.Unknotting.DiagramEquivalence.SourceArcDiffeomorphism

/-!
# Actual source charts and closed source coverage of the two-box family

The compression is an actual positive integral with an actual global inverse.
The native Circle charts preserve the real top-plus-period lift. No movie,
whole embedding, or source-coverage certificate is an input.
-/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace KnotHolonomy.Family.TwoBoxConnectorSourceCharts
open DoubleTwistLayout
open KnotHolonomy.Geometry
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Unknotting.DiagramEquivalence.Reidemeister
local instance : Fact (Module.finrank ℝ ℂ = 1+1) := Complex.finrank_real_complex_fact
local instance : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (Submonoid.unitSphere ℂ) :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle)

abbrev R3 := TwoBoxConnectorArcData.R3

def epsilon (m : ℕ) (j : Fin 4) : ℝ :=
  min (TwoBoxConnectorJetData.boxSideCollar m j/1000) (1/1000)
def transitionWidth (m : ℕ) (j : Fin 4) : ℝ :=
  min (TwoBoxConnectorJetData.boxSideCollar m j/100) (1/100)
def compressionCutoff (m : ℕ) (j : Fin 4) (v : ℝ) : ℝ :=
  1-Real.smoothTransition ((v^2-1)/transitionWidth m j)
def compressionDensity (m : ℕ) (j : Fin 4) (v : ℝ) : ℝ :=
  epsilon m j+(1/2-epsilon m j)*compressionCutoff m j v
def normalizedDensity (m : ℕ) (j : Fin 4) (v : ℝ) : ℝ :=
  compressionDensity m j v/epsilon m j
def kappa (m : ℕ) (j : Fin 4) (v : ℝ) : ℝ :=
  1/2+RegularArcClock.speedClock (compressionDensity m j) 0 v

theorem epsilon_eq (m : ℕ) (j : Fin 4) :
    epsilon m j=TwoBoxConnectorJetData.boxSideCollar m j/1000 := by
  apply min_eq_left
  linarith [TwoBoxConnectorJetData.boxSideCollar_le_half m j]
theorem transitionWidth_eq (m : ℕ) (j : Fin 4) :
    transitionWidth m j=TwoBoxConnectorJetData.boxSideCollar m j/100 := by
  apply min_eq_left
  linarith [TwoBoxConnectorJetData.boxSideCollar_le_half m j]
private theorem scalar_bounds (m : ℕ) (j : Fin 4) :
    0<epsilon m j ∧ epsilon m j≤1/2000 ∧
    0<transitionWidth m j ∧ transitionWidth m j≤1/200 := by
  rw [epsilon_eq,transitionWidth_eq]
  have hp := TwoBoxConnectorJetData.boxSideCollar_pos m j
  have hb := TwoBoxConnectorJetData.boxSideCollar_le_half m j
  constructor
  · positivity
  constructor
  · linarith
  constructor
  · positivity
  · linarith
private theorem cutoff_smooth (m : ℕ) (j : Fin 4) :
    ContDiff ℝ ∞ (compressionCutoff m j) := by
  unfold compressionCutoff
  fun_prop
private theorem cutoff_bounds (m : ℕ) (j : Fin 4) (v : ℝ) :
    0≤compressionCutoff m j v ∧ compressionCutoff m j v≤1 := by
  have ha := Real.smoothTransition.nonneg ((v^2-1)/transitionWidth m j)
  have hb := Real.smoothTransition.le_one ((v^2-1)/transitionWidth m j)
  dsimp [compressionCutoff]
  constructor <;> linarith
private theorem cutoff_neg (m : ℕ) (j : Fin 4) (v : ℝ) :
    compressionCutoff m j (-v)=compressionCutoff m j v := by
  simp [compressionCutoff]
private theorem cutoff_core (m : ℕ) (j : Fin 4) {v : ℝ} (hv : v∈Icc (-1:ℝ) 1) :
    compressionCutoff m j v=1 := by
  have hsq : v^2≤1 := by nlinarith [hv.1,hv.2]
  rw [compressionCutoff,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (scalar_bounds m j).2.2.1.le)]
  norm_num
private theorem cutoff_tail (m : ℕ) (j : Fin 4) {v : ℝ}
    (hv : 1+transitionWidth m j≤|v|) : compressionCutoff m j v=0 := by
  have hw := (scalar_bounds m j).2.2.1
  have hsq : (1+transitionWidth m j)^2≤v^2 := by
    nlinarith [sq_abs v,abs_nonneg v]
  have harg : 1≤(v^2-1)/transitionWidth m j := by
    apply (le_div_iff₀ hw).mpr
    nlinarith
  rw [compressionCutoff,Real.smoothTransition.one_of_one_le harg]
  norm_num
private theorem density_smooth (m : ℕ) (j : Fin 4) :
    ContDiff ℝ ∞ (compressionDensity m j) :=
  contDiff_const.add (contDiff_const.mul (cutoff_smooth m j))
theorem compressionDensity_bounds (m : ℕ) (j : Fin 4) (v : ℝ) :
    0<epsilon m j ∧ epsilon m j≤compressionDensity m j v ∧
    compressionDensity m j v≤1/2 := by
  have he := scalar_bounds m j
  have hc := cutoff_bounds m j v
  dsimp [compressionDensity]
  exact ⟨he.1,by nlinarith [hc.1],by nlinarith [hc.2]⟩
private theorem density_pos (m : ℕ) (j : Fin 4) (v : ℝ) :
    0<compressionDensity m j v :=
  lt_of_lt_of_le (compressionDensity_bounds m j v).1 (compressionDensity_bounds m j v).2.1
private theorem density_neg (m : ℕ) (j : Fin 4) (v : ℝ) :
    compressionDensity m j (-v)=compressionDensity m j v := by
  rw [compressionDensity,compressionDensity,cutoff_neg]
private theorem density_core (m : ℕ) (j : Fin 4) {v : ℝ} (hv : v∈Icc (-1:ℝ) 1) :
    compressionDensity m j v=1/2 := by
  rw [compressionDensity,cutoff_core m j hv]
  ring
private theorem density_tail (m : ℕ) (j : Fin 4) {v : ℝ}
    (hv : 1+transitionWidth m j≤|v|) : compressionDensity m j v=epsilon m j := by
  simp [compressionDensity,cutoff_tail m j hv]
private theorem normalized_smooth (m : ℕ) (j : Fin 4) :
    ContDiff ℝ ∞ (normalizedDensity m j) := (density_smooth m j).div_const _
private theorem normalized_pos (m : ℕ) (j : Fin 4) (v : ℝ) :
    0<normalizedDensity m j v := div_pos (density_pos m j v) (scalar_bounds m j).1
private theorem normalized_compact (m : ℕ) (j : Fin 4) :
    HasCompactSupport (fun v => normalizedDensity m j v-1) := by
  apply HasCompactSupport.intro (isCompact_Icc (a:= -(1+transitionWidth m j)) (b:=1+transitionWidth m j))
  intro v hv
  have hh : 1+transitionWidth m j≤|v| := by
    by_contra hn
    have hab := abs_lt.mp (lt_of_not_ge hn)
    exact hv ⟨hab.1.le,hab.2.le⟩
  simp [normalizedDensity,density_tail m j hh,(scalar_bounds m j).1.ne']

/-- Literal positive affine diffeomorphism; no inverse certificate is supplied. -/
def affineDiffeomorph (a b : ℝ) (hb : 0<b) : ℝ ≃ₘ[ℝ] ℝ where
  toFun v := a+b*v
  invFun s := (s-a)/b
  left_inv v := by field_simp [hb.ne']; ring
  right_inv s := by field_simp [hb.ne']; ring
  contMDiff_toFun := (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).div_const b |>.contMDiff

/-- The existing unit-tail clock, applied to the actual normalized density. -/
def kappaDiffeomorph (m : ℕ) (j : Fin 4) : ℝ ≃ₘ[ℝ] ℝ :=
  (RegularArcClock.speedClockDiffeomorph (normalizedDensity m j) (normalized_smooth m j)
    (normalized_pos m j) (normalized_compact m j) 0).trans
    (affineDiffeomorph (1/2) (epsilon m j) (scalar_bounds m j).1)
theorem kappaDiffeomorph_apply (m : ℕ) (j : Fin 4) (v : ℝ) :
    kappaDiffeomorph m j v=kappa m j v := by
  change 1/2+epsilon m j*RegularArcClock.speedClock (normalizedDensity m j) 0 v=_
  simp only [kappa,RegularArcClock.speedClock,normalizedDensity,intervalIntegral.integral_div]
  rw [mul_div_cancel₀ _ (scalar_bounds m j).1.ne']
theorem kappa_smooth (m : ℕ) (j : Fin 4) : ContDiff ℝ ∞ (kappa m j) :=
  contDiff_const.add (RegularArcClock.speedClock_smooth _ (density_smooth m j) _)
theorem kappa_hasDerivAt (m : ℕ) (j : Fin 4) (v : ℝ) :
    HasDerivAt (kappa m j) (compressionDensity m j v) v := by
  change HasDerivAt (fun x => (1/2:ℝ)+RegularArcClock.speedClock (compressionDensity m j) 0 x)
    (compressionDensity m j v) v
  exact (RegularArcClock.speedClock_hasDerivAt _ (density_smooth m j).continuous 0 v).const_add (1/2 : ℝ)
theorem kappa_strictMono (m : ℕ) (j : Fin 4) : StrictMono (kappa m j) := by
  intro s t hst
  have h := RegularArcClock.speedClock_strictMono _ (density_smooth m j).continuous (density_pos m j) 0 hst
  dsimp [kappa]
  linarith
theorem kappaDiffeomorph_symm_hasDerivAt (m : ℕ) (j : Fin 4) (s : ℝ) :
    HasDerivAt ((kappaDiffeomorph m j).symm : ℝ→ℝ)
      (compressionDensity m j ((kappaDiffeomorph m j).symm s))⁻¹ s := by
  let K := kappaDiffeomorph m j
  exact (kappa_hasDerivAt m j (K.symm s)).of_local_left_inverse
    K.symm.continuous.continuousAt (density_pos m j (K.symm s)).ne'
    (Eventually.of_forall fun y => by simpa only [←kappaDiffeomorph_apply] using K.apply_symm_apply y)
theorem kappa_core (m : ℕ) (j : Fin 4) {v : ℝ} (hv : v∈Icc (-1:ℝ) 1) :
    kappa m j v=(v+1)/2 := by
  have hi : (∫ x in (0:ℝ)..v,compressionDensity m j x) = v/2 := by
    rw [intervalIntegral.integral_congr (g:=fun _=>(1/2:ℝ))]
    · simp; ring
    · intro x hx
      apply density_core m j
      rcases le_total (0:ℝ) v with hh|hh
      · rw [uIcc_of_le hh] at hx
        exact ⟨by linarith [hx.1],by linarith [hx.2,hv.2]⟩
      · rw [uIcc_of_ge hh] at hx
        exact ⟨by linarith [hx.1,hv.1],by linarith [hx.2]⟩
  dsimp [kappa,RegularArcClock.speedClock]
  rw [hi]
  ring
private theorem kappa_neg (m : ℕ) (j : Fin 4) (v : ℝ) :
    kappa m j (-v)=1-kappa m j v := by
  have hh := intervalIntegral.integral_comp_neg (f:=compressionDensity m j) (a:=(0:ℝ)) (b:=v)
  simp only [density_neg,neg_zero] at hh
  have hi := intervalIntegral.integral_symm (f:=compressionDensity m j) (μ:=volume) (a:=-v) (b:=(0:ℝ))
  rw [←hh] at hi
  dsimp [kappa,RegularArcClock.speedClock]
  rw [hi]
  ring
private theorem kappa_ten_bound (m : ℕ) (j : Fin 4) :
    kappa m j 10<1+TwoBoxConnectorJetData.boxSideCollar m j/4 := by
  let R := 1+transitionWidth m j
  have hR : 1≤R := by dsimp [R]; linarith [(scalar_bounds m j).2.2.1]
  have hR10 : R≤10 := by dsimp [R]; linarith [(scalar_bounds m j).2.2.2]
  have h1 := kappa_core m j (by norm_num : (1:ℝ)∈Icc (-1:ℝ) 1)
  norm_num at h1
  have hu : (∫x in (1:ℝ)..R,compressionDensity m j x)≤transitionWidth m j/2 := by
    have h := intervalIntegral.integral_mono hR
      ((density_smooth m j).continuous.intervalIntegrable 1 R)
      (continuous_const.intervalIntegrable 1 R : IntervalIntegrable (fun _:ℝ=>(1/2:ℝ)) volume 1 R)
      (fun x => (compressionDensity_bounds m j x).2.2)
    simpa [R,div_eq_mul_inv] using h
  have hinc := RegularArcClock.speedClock_sub _ (density_smooth m j).continuous 0 1 R
  have htail : (∫x in R..(10:ℝ),compressionDensity m j x)=epsilon m j*(10-R) := by
    rw [intervalIntegral.integral_congr (g:=fun _=>epsilon m j)]
    · simp; ring
    · intro x hx
      rw [uIcc_of_le hR10] at hx
      apply density_tail m j
      exact hx.1.trans (le_abs_self x)
  have htinc := RegularArcClock.speedClock_sub _ (density_smooth m j).continuous 0 R 10
  rw [htail] at htinc
  have he := (scalar_bounds m j).1
  have hd := TwoBoxConnectorJetData.boxSideCollar_pos m j
  have hb : kappa m j 10≤1+transitionWidth m j/2+9*epsilon m j := by
    dsimp [kappa] at h1 ⊢
    nlinarith
  rw [epsilon_eq,transitionWidth_eq] at hb
  linarith
theorem kappa_closed_source_bound (m : ℕ) (j : Fin 4) {v : ℝ}
    (hv : v∈Icc (-10:ℝ) 10) :
    kappa m j v∈Ioo (-TwoBoxConnectorJetData.boxSideCollar m j/4)
      (1+TwoBoxConnectorJetData.boxSideCollar m j/4) := by
  have hu := kappa_ten_bound m j
  have hl := (kappa_strictMono m j).monotone hv.1
  have hh := (kappa_strictMono m j).monotone hv.2
  rw [kappa_neg m j 10] at hl
  constructor <;> linarith
theorem kappa_outside_core (m : ℕ) (j : Fin 4) {v : ℝ} (hv : 2≤|v|) :
    kappa m j v<0 ∨ 1<kappa m j v := by
  have h0 := kappa_core m j (by norm_num : (-1:ℝ)∈Icc (-1:ℝ) 1)
  have h1 := kappa_core m j (by norm_num : (1:ℝ)∈Icc (-1:ℝ) 1)
  norm_num at h0 h1
  rcases le_abs.mp hv with hh|hh
  · right
    have h := kappa_strictMono m j (show (1:ℝ)<v by linarith)
    linarith
  · left
    have h := kappa_strictMono m j (show v<(-1:ℝ) by linarith)
    linarith
theorem kappa_mem_core_iff (m : ℕ) (j : Fin 4) (v : ℝ) :
    kappa m j v∈Icc (0:ℝ) 1 ↔ v∈Icc (-1:ℝ) 1 := by
  constructor
  · intro hv
    have h0 := kappa_core m j (by norm_num : (-1:ℝ)∈Icc (-1:ℝ) 1)
    have h1 := kappa_core m j (by norm_num : (1:ℝ)∈Icc (-1:ℝ) 1)
    norm_num at h0 h1
    constructor
    · by_contra hn
      have hh := kappa_strictMono m j (lt_of_not_ge hn)
      linarith [hv.1]
    · by_contra hn
      have hh := kappa_strictMono m j (lt_of_not_ge hn)
      linarith [hv.2]
  · intro hv
    rw [kappa_core m j hv]
    constructor <;> linarith [hv.1,hv.2]




def oldExp (m : ℕ) (t : ℝ) : Circle := Circle.exp (2*Real.pi/period m*t)
private def clockRotation (P c : ℝ) (z : Circle) : Circle :=
  (Circle.exp (2*Real.pi/P*c))⁻¹*z
private def clockInverse (P c : ℝ) (z : Circle) : ℝ :=
  c+P/(2*Real.pi)*Complex.arg (clockRotation P c z : ℂ)
private theorem rotation_exp (P c t : ℝ) :
    clockRotation P c (Circle.exp (2*Real.pi/P*t))=
      Circle.exp (2*Real.pi/P*(t-c)) := by
  rw [mul_sub,Circle.exp_sub]
  simp [clockRotation,div_eq_mul_inv,mul_comm]
private theorem centered_angle_mem {P c t : ℝ} (hP : 0<P)
    (ht : t∈Ioo (c-P/2) (c+P/2)) :
    2*Real.pi/P*(t-c)∈Ioo (-Real.pi) Real.pi := by
  have ha : 0<2*Real.pi/P := div_pos (mul_pos (by norm_num) Real.pi_pos) hP
  have he : (2*Real.pi/P)*(P/2)=Real.pi := by field_simp
  have hl := mul_lt_mul_of_pos_left (show -P/2<t-c by linarith [ht.1]) ha
  have hu := mul_lt_mul_of_pos_left (show t-c<P/2 by linarith [ht.2]) ha
  rw [neg_div,mul_neg,he] at hl
  rw [he] at hu
  exact ⟨hl,hu⟩
private theorem clock_inverse_smooth (P c : ℝ) :
    ContMDiffOn (𝓡 1) 𝓘(ℝ,ℝ) ∞ (clockInverse P c)
      {z | (clockRotation P c z : ℂ)∈Complex.slitPlane} := by
  intro z hz
  have hr : ContMDiff (𝓡 1) (𝓡 1) ∞ (clockRotation P c) :=
    contMDiff_const.mul contMDiff_id
  have hi := (TripleSourceArcs.circle_arg_contMDiffAt hz).comp z hr.contMDiffAt
  have ha : ContDiff ℝ ∞ (fun x : ℝ=>c+P/(2*Real.pi)*x) := by fun_prop
  exact (ha.contMDiff.contMDiffAt.comp z hi).contMDiffWithinAt

/-- Explicit one-period open chart, with the native slit-log inverse. -/
def centeredClockChart (P c : ℝ) (hP : 0<P) : OpenPartialHomeomorph ℝ Circle where
  toFun t := Circle.exp (2*Real.pi/P*t)
  invFun := clockInverse P c
  source := Ioo (c-P/2) (c+P/2)
  target := {z | (clockRotation P c z : ℂ)∈Complex.slitPlane}
  map_source' := by
    intro t ht
    apply Complex.mem_slitPlane_iff_arg.mpr
    have hh := centered_angle_mem hP ht
    rw [rotation_exp]
    exact ⟨by rw [Circle.arg_exp hh.1 hh.2.le]; exact ne_of_lt hh.2,
      (Circle.exp _).coe_ne_zero⟩
  map_target' := by
    intro z hz
    have hh := (Complex.mem_slitPlane_iff_arg.mp hz).1
    have hl := Complex.neg_pi_lt_arg (clockRotation P c z : ℂ)
    have hu : Complex.arg (clockRotation P c z : ℂ)<Real.pi :=
      lt_of_le_of_ne (Complex.arg_le_pi _) hh
    have ha : 0<P/(2*Real.pi) := div_pos hP (mul_pos (by norm_num) Real.pi_pos)
    have he : P/(2*Real.pi)*Real.pi=P/2 := by field_simp
    have hlo := mul_lt_mul_of_pos_left hl ha
    have hup := mul_lt_mul_of_pos_left hu ha
    rw [mul_neg,he] at hlo
    rw [he] at hup
    dsimp [clockInverse]
    constructor <;> linarith
  left_inv' := by
    intro t ht
    have hh := centered_angle_mem hP ht
    dsimp [clockInverse]
    rw [rotation_exp,Circle.arg_exp hh.1 hh.2.le]
    field_simp [hP.ne',Real.pi_pos.ne']
    ring
  right_inv' := by
    intro z _
    have he : 2*Real.pi/P*(c+P/(2*Real.pi)*Complex.arg (clockRotation P c z : ℂ))=
        2*Real.pi/P*c+Complex.arg (clockRotation P c z : ℂ) := by
      field_simp [hP.ne',Real.pi_pos.ne']
    change Circle.exp (2*Real.pi/P*(c+P/(2*Real.pi)*Complex.arg (clockRotation P c z : ℂ)))=z
    rw [he,Circle.exp_add,Circle.exp_arg]
    simp [clockRotation]
  continuousOn_toFun := (PeriodicCircleCurve.scaled_exp_contMDiff P).continuous.continuousOn
  continuousOn_invFun := (clock_inverse_smooth P c).continuousOn
  open_source := isOpen_Ioo
  open_target := Complex.isOpen_slitPlane.preimage
    (continuous_subtype_val.comp (continuous_const.mul continuous_id))

private theorem centeredChart_smooth (P c : ℝ) (hP : 0<P) :
    ContMDiffOn 𝓘(ℝ,ℝ) (𝓡 1) ∞ (centeredClockChart P c hP)
      (centeredClockChart P c hP).source :=
  (PeriodicCircleCurve.scaled_exp_contMDiff P).contMDiffOn
private theorem centeredChart_inverse_smooth (P c : ℝ) (hP : 0<P) :
    ContMDiffOn (𝓡 1) 𝓘(ℝ,ℝ) ∞ (centeredClockChart P c hP).symm
      (centeredClockChart P c hP).target := clock_inverse_smooth P c

def commonClockChart (m : ℕ) : OpenPartialHomeomorph ℝ Circle :=
  centeredClockChart (period m) ((period m+width m)/2) (period_pos m)
def sourceCut (m : ℕ) : Circle := oldExp m (width m/2)
theorem commonClockChart_source (m : ℕ) :
    (commonClockChart m).source=Ioo (width m/2) (period m+width m/2) := by
  dsimp [commonClockChart,centeredClockChart]
  congr 1 <;> ring
theorem commonClockChart_apply (m : ℕ) (t : ℝ) : commonClockChart m t=oldExp m t := rfl
theorem commonClockChart_symm_apply (m : ℕ) (z : Circle) :
    (commonClockChart m).symm z=(period m+width m)/2+period m/(2*Real.pi)*Complex.arg
      (((oldExp m ((period m+width m)/2))⁻¹*z : Circle) : ℂ) := rfl
theorem commonClockChart_smooth (m : ℕ) :
    ContMDiffOn 𝓘(ℝ,ℝ) (𝓡 1) ∞ (commonClockChart m) (commonClockChart m).source :=
  centeredChart_smooth _ _ _
theorem commonClockChart_inverse_smooth (m : ℕ) :
    ContMDiffOn (𝓡 1) 𝓘(ℝ,ℝ) ∞ (commonClockChart m).symm (commonClockChart m).target :=
  centeredChart_inverse_smooth _ _ _
private theorem common_rotation_cut (m : ℕ) :
    clockRotation (period m) ((period m+width m)/2) (sourceCut m)=Circle.exp Real.pi := by
  rw [sourceCut,oldExp,rotation_exp]
  have he : 2*Real.pi/period m*(width m/2-(period m+width m)/2) = -Real.pi := by
    field_simp [(period_pos m).ne']
    ring
  rw [he]
  apply Circle.exp_eq_exp.mpr
  exact ⟨-1,by norm_num; ring⟩
theorem commonClockChart_target (m : ℕ) :
    (commonClockChart m).target={z | z≠sourceCut m} := by
  ext z
  change (clockRotation (period m) ((period m+width m)/2) z : ℂ)∈Complex.slitPlane ↔ z≠sourceCut m
  rw [Complex.mem_slitPlane_iff_arg]
  have hp : Complex.arg (Circle.exp Real.pi : ℂ)=Real.pi :=
    Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl
  constructor
  · rintro ⟨hz,_⟩ rfl
    rw [common_rotation_cut,hp] at hz
    exact hz rfl
  · intro hz
    refine ⟨?_,(clockRotation _ _ z).coe_ne_zero⟩
    intro ha
    have he : clockRotation (period m) ((period m+width m)/2) z=Circle.exp Real.pi := by
      rw [←Circle.exp_arg (clockRotation _ _ z),ha]
    have hc := common_rotation_cut m
    have heq : clockRotation (period m) ((period m+width m)/2) z=
        clockRotation (period m) ((period m+width m)/2) (sourceCut m) := he.trans hc.symm
    exact hz (mul_left_cancel heq)




private theorem scaled_delta (m : ℕ) (j : Fin 4) :
    TwoBoxSourceClock.connectorLength m j*TwoBoxConnectorJetData.boxSideCollar m j≤width m/2 := by
  have h := mul_le_mul_of_nonneg_left (TwoBoxConnectorJetData.boxSideCollar_scaled_bound m j)
    (TwoBoxFamilyCoordinates.width_positive m).le
  have he : width m*((TwoBoxSourceClock.connectorLength m j/width m)*
      TwoBoxConnectorJetData.boxSideCollar m j)=
        TwoBoxSourceClock.connectorLength m j*TwoBoxConnectorJetData.boxSideCollar m j := by
    field_simp [TwoBoxFamilyCoordinates.width_nonzero m]
  rw [he] at h
  simpa [div_eq_mul_inv] using h
private theorem lift_interval_bound (m : ℕ) (j : Fin 4) {v : ℝ} (hv : v∈Icc (-10:ℝ) 10) :
    TwoBoxConnectorArcData.oldClock m j (kappa m j v)∈
      Ioo (TwoBoxSourceClock.connectorStart m j-width m/8)
        (TwoBoxSourceClock.connectorStart m j+TwoBoxSourceClock.connectorLength m j+width m/8) := by
  have hk := kappa_closed_source_bound m j hv
  have hd := TwoBoxConnectorArcData.oldLength_pos m j
  have hs := scaled_delta m j
  have hl := mul_lt_mul_of_pos_left hk.1 hd
  have hu := mul_lt_mul_of_pos_left hk.2 hd
  dsimp [TwoBoxConnectorArcData.oldClock]
  constructor <;> nlinarith

theorem oldClock_kappa_bound (m : ℕ) (j : Fin 4) {v : ℝ} (hv : v∈Icc (-10:ℝ) 10) :
    TwoBoxConnectorArcData.oldClock m j (kappa m j v)∈
      Ioo (7*width m/8) (period m+width m/8) := by
  have h := lift_interval_bound m j hv
  have hs : width m≤TwoBoxSourceClock.connectorStart m j := by
    fin_cases j <;> norm_num [TwoBoxSourceClock.connectorStart] <;> linarith [width_ge_two m]
  have he := TwoBoxSourceClock.connectorStart_end_le_period m j
  constructor <;> linarith [h.1,h.2]
private theorem lift_mem_common (m : ℕ) (j : Fin 4) {v : ℝ} (hv : v∈Ioo (-10:ℝ) 10) :
    TwoBoxConnectorArcData.oldClock m j (kappa m j v)∈(commonClockChart m).source := by
  rw [commonClockChart_source]
  have h := oldClock_kappa_bound m j ⟨hv.1.le,hv.2.le⟩
  constructor <;> linarith [h.1,h.2,width_ge_two m]
private def sourceLiftDiffeomorph (m : ℕ) (j : Fin 4) : ℝ ≃ₘ[ℝ] ℝ :=
  (kappaDiffeomorph m j).trans (affineDiffeomorph (TwoBoxSourceClock.connectorStart m j)
    (TwoBoxSourceClock.connectorLength m j) (TwoBoxConnectorArcData.oldLength_pos m j))
private theorem sourceLift_apply (m : ℕ) (j : Fin 4) (v : ℝ) :
    sourceLiftDiffeomorph m j v=TwoBoxConnectorArcData.oldClock m j (kappa m j v) := by
  change TwoBoxSourceClock.connectorStart m j+
    TwoBoxSourceClock.connectorLength m j*kappaDiffeomorph m j v=_
  rw [kappaDiffeomorph_apply]
  rfl

/-- Four concrete charts: actual global lift, common native chart, fixed restriction. -/
def sourceArc (m : ℕ) (j : Fin 4) : Reidemeister.SourceArc := by
  let L := sourceLiftDiffeomorph m j
  let c := commonClockChart m
  let e := L.toHomeomorph.toOpenPartialHomeomorph.trans c
  let a := e.restrOpen (Ioo (-10:ℝ) 10) isOpen_Ioo
  have hs : a.source=Ioo (-10:ℝ) 10 := by
    ext v
    change (v∈e.source ∧ v∈Ioo (-10:ℝ) 10) ↔ v∈Ioo (-10:ℝ) 10
    refine ⟨And.right,fun hv=>⟨?_,hv⟩⟩
    change v∈(univ : Set ℝ) ∧ L v∈c.source
    refine ⟨mem_univ _,?_⟩
    rw [sourceLift_apply]
    exact lift_mem_common m j hv
  have he : ContMDiffOn 𝓘(ℝ,ℝ) (𝓡 1) ∞ e e.source :=
    (commonClockChart_smooth m).comp (L.contMDiff.contMDiffOn.mono inter_subset_left) inter_subset_right
  have hi : ContMDiffOn (𝓡 1) 𝓘(ℝ,ℝ) ∞ e.symm e.target :=
    L.symm.contMDiff.comp_contMDiffOn ((commonClockChart_inverse_smooth m).mono inter_subset_left)
  exact ⟨a,hs,he.mono inter_subset_left,hi.mono inter_subset_left⟩
theorem sourceArc_apply (m : ℕ) (j : Fin 4) (v : ℝ) :
    (sourceArc m j).chart v=TwoBoxConnectorArcData.sourcePoint m j (kappa m j v) := by
  change commonClockChart m (sourceLiftDiffeomorph m j v)=_
  rw [sourceLift_apply,commonClockChart_apply]
  rfl
theorem sourceArc_inverse_sourcePoint (m : ℕ) (j : Fin 4) {v : ℝ} (hv : v∈Ioo (-10:ℝ) 10) :
    (sourceArc m j).chart.symm (TwoBoxConnectorArcData.sourcePoint m j (kappa m j v))=v := by
  rw [←sourceArc_apply]
  exact (sourceArc m j).chart.left_inv (by rwa [(sourceArc m j).source_eq])
private theorem kappa_image_Ioo (m : ℕ) (j : Fin 4) (a b : ℝ) :
    kappa m j '' Ioo a b=Ioo (kappa m j a) (kappa m j b) := by
  ext s
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨kappa_strictMono m j hv.1,kappa_strictMono m j hv.2⟩
  · intro hs
    let v := (kappaDiffeomorph m j).symm s
    have he : kappa m j v=s := by
      rw [←kappaDiffeomorph_apply]
      exact (kappaDiffeomorph m j).apply_symm_apply s
    refine ⟨v,⟨?_,?_⟩,he⟩
    · by_contra hn
      have h := (kappa_strictMono m j).monotone (le_of_not_gt hn)
      rw [he] at h
      linarith [hs.1]
    · by_contra hn
      have h := (kappa_strictMono m j).monotone (le_of_not_gt hn)
      rw [he] at h
      linarith [hs.2]
private theorem kappa_image_Icc (m : ℕ) (j : Fin 4) (a b : ℝ) :
    kappa m j '' Icc a b=Icc (kappa m j a) (kappa m j b) := by
  ext s
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨(kappa_strictMono m j).monotone hv.1,(kappa_strictMono m j).monotone hv.2⟩
  · intro hs
    let v := (kappaDiffeomorph m j).symm s
    have he : kappa m j v=s := by
      rw [←kappaDiffeomorph_apply]
      exact (kappaDiffeomorph m j).apply_symm_apply s
    refine ⟨v,⟨?_,?_⟩,he⟩
    · by_contra hn
      have h := kappa_strictMono m j (lt_of_not_ge hn)
      rw [he] at h
      linarith [hs.1]
    · by_contra hn
      have h := kappa_strictMono m j (lt_of_not_ge hn)
      rw [he] at h
      linarith [hs.2]
theorem sourceArc_target (m : ℕ) (j : Fin 4) :
    (sourceArc m j).chart.target=TwoBoxConnectorArcData.sourcePoint m j ''
      Ioo (kappa m j (-10)) (kappa m j 10) := by
  rw [←(sourceArc m j).chart.image_source_eq_target,(sourceArc m j).source_eq,←kappa_image_Ioo m j]
  rw [image_image]
  congr 1
  funext v
  exact sourceArc_apply m j v
theorem sourceArc_compactCore (m : ℕ) (j : Fin 4) :
    (sourceArc m j).compactCore=TwoBoxConnectorArcData.sourcePoint m j ''
      Icc (kappa m j (-2)) (kappa m j 2) := by
  rw [SourceArc.compactCore,←kappa_image_Icc m j,image_image]
  congr 1
  funext v
  exact sourceArc_apply m j v
theorem sourceArc_core (m : ℕ) (j : Fin 4) :
    SourceArcDiffeomorphism.core (sourceArc m j)=
      TwoBoxConnectorArcData.sourcePoint m j '' Icc (0:ℝ) 1 := by
  have h0 := kappa_core m j (by norm_num : (-1:ℝ)∈Icc (-1:ℝ) 1)
  have h1 := kappa_core m j (by norm_num : (1:ℝ)∈Icc (-1:ℝ) 1)
  norm_num at h0 h1
  have he : SourceArcDiffeomorphism.core (sourceArc m j)=
      TwoBoxConnectorArcData.sourcePoint m j '' Icc (kappa m j (-1)) (kappa m j 1) := by
    rw [SourceArcDiffeomorphism.core,←kappa_image_Icc m j,image_image]
    congr 1
    funext v
    exact sourceArc_apply m j v
  simpa only [h0,h1] using he
theorem sourcePoint_core_chart (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    (2*s-1)∈(sourceArc m j).chart.source ∧
    (sourceArc m j).chart (2*s-1)=TwoBoxConnectorArcData.sourcePoint m j s := by
  have hv : (2*s-1)∈Icc (-1:ℝ) 1 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  constructor
  · rw [(sourceArc m j).source_eq]
    constructor <;> linarith [hv.1,hv.2]
  · rw [sourceArc_apply,kappa_core m j hv]
    congr 1
    ring
theorem sourceArc_disjoint (m : ℕ) (j k : Fin 4) (hjk : j≠k) :
    Disjoint (sourceArc m j).chart.target (sourceArc m k).chart.target := by
  rw [Set.disjoint_left]
  intro z hzj hzk
  rw [←(sourceArc m j).chart.image_source_eq_target] at hzj
  rw [←(sourceArc m k).chart.image_source_eq_target] at hzk
  obtain ⟨v,hv,rfl⟩ := hzj
  obtain ⟨w,hw,he⟩ := hzk
  rw [(sourceArc m j).source_eq] at hv
  rw [(sourceArc m k).source_eq] at hw
  have hjmem := lift_mem_common m j hv
  have hkmem := lift_mem_common m k hw
  have heclock : TwoBoxConnectorArcData.oldClock m k (kappa m k w)=
      TwoBoxConnectorArcData.oldClock m j (kappa m j v) := by
    have harg : commonClockChart m (TwoBoxConnectorArcData.oldClock m k (kappa m k w))=
        commonClockChart m (TwoBoxConnectorArcData.oldClock m j (kappa m j v)) := by
      simpa only [commonClockChart_apply,oldExp,TwoBoxConnectorArcData.sourcePoint,sourceArc_apply] using he
    have hh := congrArg (commonClockChart m).symm harg
    rwa [(commonClockChart m).left_inv hkmem,(commonClockChart m).left_inv hjmem] at hh
  have hjb := lift_interval_bound m j ⟨hv.1.le,hv.2.le⟩
  have hkb := lift_interval_bound m k ⟨hw.1.le,hw.2.le⟩
  rcases lt_or_gt_of_ne hjk with hlt|hlt
  · have hg := TwoBoxConnectorArcData.connectorStart_gap m j k hlt
    linarith [hjb.2,hkb.1,width_ge_two m]
  · have hg := TwoBoxConnectorArcData.connectorStart_gap m k j hlt
    linarith [hkb.2,hjb.1,width_ge_two m]




/-- Actual eight-piece clock, with traversal parameters increasing on every piece. -/
def pieceLength (m : ℕ) (e : Fin 8) : ℝ := edgeTime m e.succ-edgeTime m e.castSucc
def pieceClock (m : ℕ) (e : Fin 8) (u : ℝ) : ℝ := edgeTime m e.castSucc+pieceLength m e*u
def pieceSource (m : ℕ) (e : Fin 8) (u : ℝ) : Circle := oldExp m (pieceClock m e u)
def pieceParameter (m : ℕ) (e : Fin 8) (t : ℝ) : ℝ := (t-edgeTime m e.castSucc)/pieceLength m e
def physicalBox : Fin 4→Fin 2×Fin 2 := ![(0,0),(1,0),(0,1),(1,1)]
def boxPiece : Fin 4→Fin 8 := ![0,2,4,6]
def connectorPiece : Fin 4→Fin 8 := ![1,3,5,7]
def traversalBoxParameter (b : Fin 4) (u : ℝ) : ℝ := if boxOrientation b=1 then u else 1-u
def oldRepresentative (m : ℕ) (z : Circle) : ℝ :=
  toIcoMod (period_pos m) 0 (period m/(2*Real.pi)*Complex.arg (z : ℂ))
private theorem edge_strictMono (m : ℕ) : StrictMono (edgeTime m) := by
  intro a b hab
  have hw := width_ge_two m
  fin_cases a <;> fin_cases b
  all_goals norm_num at hab
  all_goals norm_num [edgeTime,period]
  all_goals linarith

theorem pieceLength_pos (m : ℕ) (e : Fin 8) : 0<pieceLength m e := by
  apply sub_pos.mpr
  apply edge_strictMono m
  change e.val<e.val+1
  omega
private theorem pieceClock_strictMono (m : ℕ) (e : Fin 8) : StrictMono (pieceClock m e) := by
  intro u v huv
  have h := mul_lt_mul_of_pos_left huv (pieceLength_pos m e)
  dsimp [pieceClock]
  linarith
@[simp] private theorem pieceClock_zero (m : ℕ) (e : Fin 8) :
    pieceClock m e 0=edgeTime m e.castSucc := by simp [pieceClock]
@[simp] private theorem pieceClock_one (m : ℕ) (e : Fin 8) :
    pieceClock m e 1=edgeTime m e.succ := by dsimp [pieceClock,pieceLength]; ring
private theorem pieceClock_range (m : ℕ) (e : Fin 8) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    pieceClock m e u∈Icc (edgeTime m e.castSucc) (edgeTime m e.succ) := by
  have hl := (pieceClock_strictMono m e).monotone hu.1
  have hh := (pieceClock_strictMono m e).monotone hu.2
  simpa only [pieceClock_zero,pieceClock_one,mem_Icc] using And.intro hl hh
private theorem pieceClock_period_range (m : ℕ) (e : Fin 8) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    pieceClock m e u∈Icc (0:ℝ) (period m) := by
  have h := pieceClock_range m e hu
  have hlo := (edge_strictMono m).monotone (show (0:Fin 9)≤e.castSucc by simp)
  have hhi := (edge_strictMono m).monotone (show e.succ≤(8:Fin 9) by change e.val+1≤8; omega)
  norm_num [edgeTime] at hlo hhi
  exact ⟨hlo.trans h.1,h.2.trans hhi⟩
theorem pieceClock_connector (m : ℕ) (j : Fin 4) (u : ℝ) :
    pieceClock m (connectorPiece j) u=TwoBoxConnectorArcData.oldClock m j u := by
  fin_cases j <;> norm_num [pieceClock,pieceLength,connectorPiece,edgeTime,
    TwoBoxConnectorArcData.oldClock,TwoBoxSourceClock.connectorStart,
    TwoBoxSourceClock.connectorLength,period] <;> ring_nf <;> simp
theorem pieceClock_box (m : ℕ) (b : Fin 4) (u : ℝ) :
    pieceClock m (boxPiece b) u=TwoBoxFamilyCoordinates.oldBoxClock m
      (physicalBox b).1 (physicalBox b).2 (traversalBoxParameter b u) := by
  rw [TwoBoxFamilyCoordinates.oldBoxClock_affine]
  fin_cases b <;> norm_num [pieceClock,pieceLength,boxPiece,edgeTime,physicalBox,
    traversalBoxParameter,boxOrientation,boxStart,DoubleTwistCrossingIndex.physicalBoxTraversal] <;> ring_nf <;> simp
theorem pieceParameter_mem (m : ℕ) (e : Fin 8) {t : ℝ}
    (ht : t∈Icc (edgeTime m e.castSucc) (edgeTime m e.succ)) :
    pieceParameter m e t∈Icc (0:ℝ) 1 := by
  constructor
  · exact div_nonneg (sub_nonneg.mpr ht.1) (pieceLength_pos m e).le
  · apply (div_le_iff₀ (pieceLength_pos m e)).mpr
    dsimp [pieceLength]
    linarith [ht.2]
theorem pieceClock_pieceParameter (m : ℕ) (e : Fin 8) (t : ℝ) :
    pieceClock m e (pieceParameter m e t)=t := by
  dsimp [pieceClock,pieceParameter]
  rw [mul_div_cancel₀ _ (pieceLength_pos m e).ne']
  ring

theorem closed_clock_coverage (m : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) (period m)) :
    ∃e : Fin 8,t∈Icc (edgeTime m e.castSucc) (edgeTime m e.succ) := by
  by_cases h0 : t≤width m
  · exact ⟨0,by simpa [edgeTime] using And.intro ht.1 h0⟩
  by_cases h1 : t≤2*width m+10
  · exact ⟨1,by simpa [edgeTime] using And.intro (le_of_lt (lt_of_not_ge h0)) h1⟩
  by_cases h2 : t≤3*width m+10
  · exact ⟨2,by simpa [edgeTime] using And.intro (le_of_lt (lt_of_not_ge h1)) h2⟩
  by_cases h3 : t≤3*width m+14
  · exact ⟨3,by simpa [edgeTime] using And.intro (le_of_lt (lt_of_not_ge h2)) h3⟩
  by_cases h4 : t≤4*width m+14
  · exact ⟨4,by simpa [edgeTime] using And.intro (le_of_lt (lt_of_not_ge h3)) h4⟩
  by_cases h5 : t≤5*width m+24
  · exact ⟨5,by simpa [edgeTime] using And.intro (le_of_lt (lt_of_not_ge h4)) h5⟩
  by_cases h6 : t≤6*width m+24
  · exact ⟨6,by simpa [edgeTime] using And.intro (le_of_lt (lt_of_not_ge h5)) h6⟩
  exact ⟨7,by simpa [edgeTime] using And.intro (le_of_lt (lt_of_not_ge h6)) ht.2⟩
theorem oldRepresentative_mem (m : ℕ) (z : Circle) :
    oldRepresentative m z∈Ico (0:ℝ) (period m) := by
  simpa [oldRepresentative] using toIcoMod_mem_Ico (period_pos m) 0 (period m/(2*Real.pi)*Complex.arg (z : ℂ))
theorem oldExp_oldRepresentative (m : ℕ) (z : Circle) : oldExp m (oldRepresentative m z)=z := by
  let t := period m/(2*Real.pi)*Complex.arg (z : ℂ)
  have hmod := (toIcoMod_add_toIcoDiv_zsmul (period_pos m) 0 t).symm
  have he : oldExp m t=oldExp m (oldRepresentative m z) := by
    apply Circle.exp_eq_exp.mpr
    refine ⟨toIcoDiv (period_pos m) 0 t,?_⟩
    have hc := congrArg (fun x : ℝ=>2*Real.pi/period m*x) hmod
    simp only [zsmul_eq_mul] at hc
    change 2*Real.pi/period m*t=_
    rw [hc]
    dsimp [oldRepresentative,t]
    field_simp [(period_pos m).ne',Real.pi_pos.ne']
  have harg : oldExp m t=z := by
    change Circle.exp (2*Real.pi/period m*(period m/(2*Real.pi)*Complex.arg (z : ℂ)))=z
    have hh : 2*Real.pi/period m*(period m/(2*Real.pi)*Complex.arg (z : ℂ))=Complex.arg (z : ℂ) := by
      field_simp [(period_pos m).ne',Real.pi_pos.ne']
    rw [hh,Circle.exp_arg]
  exact he.symm.trans harg
theorem closed_piece_coverage (m : ℕ) (z : Circle) :
    ∃(e : Fin 8)(u : ℝ),u∈Icc (0:ℝ) 1 ∧ pieceSource m e u=z := by
  have hr := oldRepresentative_mem m z
  obtain ⟨e,he⟩ := closed_clock_coverage m ⟨hr.1,hr.2.le⟩
  refine ⟨e,pieceParameter m e (oldRepresentative m z),pieceParameter_mem m e he,?_⟩
  rw [pieceSource,pieceClock_pieceParameter,oldExp_oldRepresentative]

private theorem oldExp_eq_closed_iff (m : ℕ) {a b : ℝ}
    (ha : a∈Icc (0:ℝ) (period m)) (hb : b∈Icc (0:ℝ) (period m)) :
    oldExp m a=oldExp m b ↔ a=b ∨ (a=0 ∧ b=period m) ∨ (a=period m ∧ b=0) := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp h
    have hP := period_pos m
    have hp := Real.pi_pos
    have he : a=b+(n:ℝ)*period m := by
      calc a=period m/(2*Real.pi)*(2*Real.pi/period m*a) := by field_simp [hP.ne',hp.ne']
        _=period m/(2*Real.pi)*(2*Real.pi/period m*b+(n:ℝ)*(2*Real.pi)) :=
          congrArg (fun x=>period m/(2*Real.pi)*x) hn
        _=b+(n:ℝ)*period m := by field_simp [hP.ne',hp.ne']
    have hl : (-1:ℝ)≤(n:ℝ) := by nlinarith [ha.1,hb.2]
    have hu : (n:ℝ)≤1 := by nlinarith [ha.2,hb.1]
    have hi : (-1:ℤ)≤n ∧ n≤1 := by exact_mod_cast And.intro hl hu
    have hncase : n= -1 ∨ n=0 ∨ n=1 := by omega
    rcases hncase with hncase|hncase|hncase
    · right; left
      rw [hncase] at he
      norm_num at he
      constructor <;> linarith [ha.1,hb.2]
    · left
      simpa [hncase] using he
    · right; right
      rw [hncase] at he
      norm_num at he
      constructor <;> linarith [ha.2,hb.1]
  · rintro (rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · apply Circle.exp_eq_exp.mpr
      refine ⟨-1,?_⟩
      field_simp [(period_pos m).ne']
      norm_num
    · apply Circle.exp_eq_exp.mpr
      refine ⟨1,?_⟩
      field_simp [(period_pos m).ne']
      norm_num

private theorem pieceClock_zero_iff (m : ℕ) (e : Fin 8) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    pieceClock m e u=0 ↔ e=0 ∧ u=0 := by
  constructor
  · intro hz
    have hr := pieceClock_range m e hu
    have hlo := (edge_strictMono m).monotone (show (0:Fin 9)≤e.castSucc by simp)
    change (0:ℝ)≤edgeTime m e.castSucc at hlo
    have hh : edgeTime m e.castSucc=edgeTime m 0 := by rw [edgeTime_zero]; linarith [hr.1]
    have he := (edge_strictMono m).injective hh
    have he0 : e=0 := by apply Fin.ext; exact congrArg (fun x : Fin 9=>x.val) he
    subst e
    refine ⟨rfl,?_⟩
    apply (pieceClock_strictMono m 0).injective
    simpa [pieceClock_zero,edgeTime] using hz
  · rintro ⟨rfl,rfl⟩
    simp [pieceClock_zero,edgeTime]
private theorem pieceClock_period_iff (m : ℕ) (e : Fin 8) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    pieceClock m e u=period m ↔ e=7 ∧ u=1 := by
  constructor
  · intro hz
    have hr := pieceClock_range m e hu
    have hhi := (edge_strictMono m).monotone (show e.succ≤(8:Fin 9) by change e.val+1≤8; omega)
    change edgeTime m e.succ≤period m at hhi
    have hh : edgeTime m e.succ=edgeTime m 8 := by rw [edgeTime_last]; linarith [hr.2]
    have he := (edge_strictMono m).injective hh
    have he7 : e=7 := by apply Fin.ext; have hh := congrArg Fin.val he; change e.val+1=8 at hh; omega
    subst e
    refine ⟨rfl,?_⟩
    apply (pieceClock_strictMono m 7).injective
    simpa [pieceClock_one,edgeTime] using hz
  · rintro ⟨rfl,rfl⟩
    simp [pieceClock_one,edgeTime]
private theorem ordered_piece_sameClock (m : ℕ) (e f : Fin 8) (hef : e<f) {u v : ℝ}
    (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1)
    (he : pieceClock m e u=pieceClock m f v) : e.val+1=f.val ∧ u=1 ∧ v=0 := by
  have hre := pieceClock_range m e hu
  have hrf := pieceClock_range m f hv
  by_cases hn : e.val+1=f.val
  · have hfin : e.succ=f.castSucc := Fin.ext hn
    have hclock : edgeTime m e.succ=edgeTime m f.castSucc := congrArg (edgeTime m) hfin
    have h1 : pieceClock m e u=edgeTime m e.succ := by linarith [hre.2,hrf.1]
    have h0 : pieceClock m f v=edgeTime m f.castSucc := by linarith [hre.2,hrf.1]
    refine ⟨hn,?_,?_⟩
    · apply (pieceClock_strictMono m e).injective
      simpa only [pieceClock_one] using h1
    · apply (pieceClock_strictMono m f).injective
      simpa only [pieceClock_zero] using h0
  · have hgap : edgeTime m e.succ<edgeTime m f.castSucc := by
      apply edge_strictMono m
      change e.val+1<f.val
      change e.val<f.val at hef
      omega
    linarith [hre.2,hrf.1]

/-- Closed pieces overlap only at the literal adjacent endpoints and the 0/P wrap. -/
theorem closed_piece_source_eq_iff (m : ℕ) (e f : Fin 8) {u v : ℝ}
    (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) :
    pieceSource m e u=pieceSource m f v ↔
      (e=f ∧ u=v) ∨ (e.val+1=f.val ∧ u=1 ∧ v=0) ∨
      (f.val+1=e.val ∧ u=0 ∧ v=1) ∨
      (e=0 ∧ f=7 ∧ u=0 ∧ v=1) ∨ (e=7 ∧ f=0 ∧ u=1 ∧ v=0) := by
  change oldExp m (pieceClock m e u)=oldExp m (pieceClock m f v) ↔ _
  rw [oldExp_eq_closed_iff m (pieceClock_period_range m e hu) (pieceClock_period_range m f hv)]
  constructor
  · rintro (he|⟨h0,hP⟩|⟨hP,h0⟩)
    · by_cases hef : e=f
      · left
        subst f
        exact ⟨rfl,(pieceClock_strictMono m e).injective he⟩
      · rcases lt_or_gt_of_ne hef with hlt|hlt
        · right; left
          exact ordered_piece_sameClock m e f hlt hu hv he
        · right; right; left
          have h := ordered_piece_sameClock m f e hlt hv hu he.symm
          exact ⟨h.1,h.2.2,h.2.1⟩
    · have h0' := (pieceClock_zero_iff m e hu).mp h0
      have hP' := (pieceClock_period_iff m f hv).mp hP
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0'.1,hP'.1,h0'.2,hP'.2⟩)))
    · have hP' := (pieceClock_period_iff m e hu).mp hP
      have h0' := (pieceClock_zero_iff m f hv).mp h0
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hP'.1,h0'.1,hP'.2,h0'.2⟩)))
  · rintro (⟨rfl,rfl⟩|⟨hn,rfl,rfl⟩|⟨hn,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩)
    · exact Or.inl rfl
    · left
      rw [pieceClock_one,pieceClock_zero]
      exact congrArg (edgeTime m) (Fin.ext hn)
    · left
      rw [pieceClock_zero,pieceClock_one]
      exact (congrArg (edgeTime m) (Fin.ext hn)).symm
    · right; left
      simp [pieceClock_zero,pieceClock_one,edgeTime]
    · right; right
      simp [pieceClock_zero,pieceClock_one,edgeTime]

private theorem traversalBoxParameter_mem (b : Fin 4) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    traversalBoxParameter b u∈Icc (0:ℝ) 1 := by
  fin_cases b <;> norm_num [traversalBoxParameter,boxOrientation] <;>
    constructor <;> linarith [hu.1,hu.2]
private theorem actual_box_piece_source (m : ℕ) (p i : Fin 2) (u : ℝ) :
    pieceSource m (boxPiece (DoubleTwistCrossingIndex.physicalBoxTraversal p i))
      (traversalBoxParameter (DoubleTwistCrossingIndex.physicalBoxTraversal p i) u)=
        oldExp m (TwoBoxFamilyCoordinates.oldBoxClock m p i u) := by
  rw [pieceSource,pieceClock_box]
  fin_cases p <;> fin_cases i <;>
    norm_num [physicalBox,traversalBoxParameter,boxOrientation,DoubleTwistCrossingIndex.physicalBoxTraversal]
private theorem sub_one_eq_zero (u : ℝ) : 1-u=0 ↔ u=1 := by constructor <;> intro h <;> linarith
private theorem sub_one_eq_one (u : ℝ) : 1-u=1 ↔ u=0 := by constructor <;> intro h <;> linarith

theorem connector_closed_box_source_iff (m : ℕ) (j : Fin 4) (p i : Fin 2) {s u : ℝ}
    (hs : s∈Icc (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1) :
    TwoBoxConnectorArcData.sourcePoint m j s=oldExp m (TwoBoxFamilyCoordinates.oldBoxClock m p i u) ↔
      (s=0 ∧ (p,i)=TwoBoxConnectorArcData.startBox j ∧ u=TwoBoxConnectorArcData.startBoxParameter j) ∨
      (s=1 ∧ (p,i)=TwoBoxConnectorArcData.endBox j ∧ u=TwoBoxConnectorArcData.endBoxParameter j) := by
  let b := DoubleTwistCrossingIndex.physicalBoxTraversal p i
  have hh := closed_piece_source_eq_iff m (connectorPiece j) (boxPiece b) hs (traversalBoxParameter_mem b hu)
  have hc : pieceSource m (connectorPiece j) s=TwoBoxConnectorArcData.sourcePoint m j s := by
    rw [pieceSource,pieceClock_connector]
    rfl
  rw [hc,actual_box_piece_source] at hh
  fin_cases j <;> fin_cases p <;> fin_cases i
  all_goals norm_num [b,connectorPiece,boxPiece,traversalBoxParameter,boxOrientation,
    DoubleTwistCrossingIndex.physicalBoxTraversal,TwoBoxConnectorArcData.startBox,
    TwoBoxConnectorArcData.endBox,TwoBoxConnectorArcData.startBoxParameter,
    TwoBoxConnectorArcData.endBoxParameter] at hh ⊢
  all_goals simpa [sub_one_eq_zero,sub_one_eq_one,and_assoc,and_left_comm,and_comm] using hh

/-- The omitted chart point is explicitly the interior midpoint of closed box zero. -/
theorem sourceCut_box0 (m : ℕ) :
    sourceCut m=oldExp m (TwoBoxFamilyCoordinates.oldBoxClock m 0 0 (1/2)) ∧
    sourceCut m=pieceSource m 0 (1/2) ∧ width m/2∈Ioo (0:ℝ) (width m) := by
  have hw := TwoBoxFamilyCoordinates.width_positive m
  constructor
  · rw [sourceCut,TwoBoxFamilyCoordinates.oldBoxClock_affine]
    norm_num [boxStart,DoubleTwistCrossingIndex.physicalBoxTraversal,boxOrientation]
    congr 1
    ring
  constructor
  · change oldExp m (width m/2)=oldExp m (pieceClock m 0 (1/2))
    congr 1
    norm_num [pieceClock,pieceLength,edgeTime]
    ring
  · constructor <;> linarith

theorem sourceCut_not_mem_sourceArc (m : ℕ) (j : Fin 4) :
    sourceCut m∉(sourceArc m j).chart.target := by
  intro hz
  rw [←(sourceArc m j).chart.image_source_eq_target] at hz
  obtain ⟨v,hv,he⟩ := hz
  rw [(sourceArc m j).source_eq] at hv
  have hmem := (commonClockChart m).map_source (lift_mem_common m j hv)
  rw [commonClockChart_target] at hmem
  apply hmem
  simpa only [commonClockChart_apply,oldExp,TwoBoxConnectorArcData.sourcePoint,sourceArc_apply] using he

/-- Real clocks retain the top period shift, including the boxed tail. -/
theorem real_top_end_add_period (m : ℕ) (s : ℝ) :
    TwoBoxConnectorArcData.oldClock m 3 s=
      TwoBoxFamilyCoordinates.oldBoxClock m 0 0 (TwoBoxConnectorJetData.endBoxSourceParameter m 3 s)+period m :=
  TwoBoxConnectorJetData.oldClock_top_end_add_period m s

theorem sourceArc_start_tail_box (m : ℕ) (j : Fin 4) {v : ℝ}
    (hv : v∈(sourceArc m j).chart.source) (hk : kappa m j v≤0) :
    TwoBoxConnectorJetData.startBoxSourceParameter m j (kappa m j v)∈Icc (0:ℝ) 1 ∧
    (sourceArc m j).chart v=oldExp m (TwoBoxFamilyCoordinates.oldBoxClock m
      (TwoBoxConnectorArcData.startBox j).1 (TwoBoxConnectorArcData.startBox j).2
      (TwoBoxConnectorJetData.startBoxSourceParameter m j (kappa m j v))) := by
  rw [(sourceArc m j).source_eq] at hv
  have hb := kappa_closed_source_bound m j ⟨hv.1.le,hv.2.le⟩
  have hd := TwoBoxConnectorJetData.boxSideCollar_pos m j
  constructor
  · apply TwoBoxConnectorJetData.startBoxSourceParameter_mem
    exact ⟨by linarith [hb.1],hk⟩
  · rw [sourceArc_apply,TwoBoxConnectorJetData.sourcePoint_startBox]
    rfl

theorem sourceArc_end_tail_box (m : ℕ) (j : Fin 4) {v : ℝ}
    (hv : v∈(sourceArc m j).chart.source) (hk : 1≤kappa m j v) :
    TwoBoxConnectorJetData.endBoxSourceParameter m j (kappa m j v)∈Icc (0:ℝ) 1 ∧
    (sourceArc m j).chart v=oldExp m (TwoBoxFamilyCoordinates.oldBoxClock m
      (TwoBoxConnectorArcData.endBox j).1 (TwoBoxConnectorArcData.endBox j).2
      (TwoBoxConnectorJetData.endBoxSourceParameter m j (kappa m j v))) := by
  rw [(sourceArc m j).source_eq] at hv
  have hb := kappa_closed_source_bound m j ⟨hv.1.le,hv.2.le⟩
  have hd := TwoBoxConnectorJetData.boxSideCollar_pos m j
  constructor
  · apply TwoBoxConnectorJetData.endBoxSourceParameter_mem
    exact ⟨hk,by linarith [hb.2]⟩
  · rw [sourceArc_apply,TwoBoxConnectorJetData.sourcePoint_endBox]
    rfl

end KnotHolonomy.Family.TwoBoxConnectorSourceCharts



