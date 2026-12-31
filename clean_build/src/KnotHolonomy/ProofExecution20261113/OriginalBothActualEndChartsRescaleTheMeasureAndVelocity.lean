import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import KnotHolonomy.ProofExecution20261113.OriginalEndConeMetricHasItsActualNormalizedSpatialCells
import KnotHolonomy.ProofExecution20261113.OriginalEndConeLocalRowsHaveTheirActualFlatPerturbation
import KnotHolonomy.ProofExecution20261113.OriginalTheSamePulledGaugeControlsAllPhysicalCosts

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 780000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100

open Set Function Manifold Bundle FiberBundle Filter NormedSpace
open scoped Topology Manifold ContDiff Quaternion Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open SingularAnalysis SingularAnalysis.FixedCone SphereIntegration FixedConeBridge FixedConeFamilyBridge
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
open MeasureTheory
open scoped ENNReal
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism (UnitS3)
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open Topology Metric
open scoped InnerProductSpace NNReal
open KnotHolonomy.FullContracts20261013
open private Forward Backward vel row from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePulledGaugeControlsAllPhysicalCosts
open private actual_end_frame_equiv from
  KnotHolonomy.ProofExecution20261113.OriginalEndConeMetricHasItsActualNormalizedSpatialCells
open private scalar_row_eval_le from
  KnotHolonomy.ProofExecution20261113.OriginalEndConeLocalRowsHaveTheirActualFlatPerturbation

namespace KnotHolonomy.ProofExecution20261113.OriginalBothActualEndChartsRescaleTheMeasureAndVelocity

private abbrev Sp := EuclideanSpace ℝ (Fin 3)
private abbrev V₃ := (volume : Measure Sp)
private abbrev unitMass := V₃.restrict (ball (0:Sp) 1)

private theorem scale_ball {s : ℝ} (hs : 0 < s) (x : Sp) (r : ℝ) :
    s • x ∈ ball (0 : Sp) (s*r) ↔ x ∈ ball 0 r := by
  rw [mem_ball,dist_zero_right,mem_ball,dist_zero_right,norm_smul,
    Real.norm_eq_abs,abs_of_pos hs,mul_lt_mul_iff_right₀ hs]

private theorem scale_closedBall {s : ℝ} (hs : 0 < s) (x : Sp) (r : ℝ) :
    s • x ∈ closedBall (0 : Sp) (s*r) ↔ x ∈ closedBall 0 r := by
  rw [mem_closedBall,dist_zero_right,mem_closedBall,dist_zero_right,norm_smul,
    Real.norm_eq_abs,abs_of_pos hs,mul_le_mul_iff_right₀ hs]

private theorem scale_preimage.{u} {P : Type u} [MeasurableSpace P]
    (p : Sp → P) {s : ℝ} (hs : 0 < s) (A : Set P) :
    unitMass ((fun x => p (s • x)) ⁻¹' A) =
      ENNReal.ofReal |(s ^ Module.finrank ℝ Sp)⁻¹| *
        V₃ (p ⁻¹' A ∩ ball (0 : Sp) s) := by
  rw [Measure.restrict_apply' isOpen_ball.measurableSet,
    ← Measure.addHaar_preimage_smul V₃ hs.ne']
  congr 1
  ext x
  change (p (s • x) ∈ A ∧ x ∈ ball 0 1) ↔
    p (s • x) ∈ A ∧ s • x ∈ ball 0 s
  exact and_congr Iff.rfl (by simpa only [mul_one] using (scale_ball hs x 1).symm)

/-- Both directions compare the same physical pushforward on the same ball. -/
private theorem scaled_comparison.{u} {P : Type u} [MeasurableSpace P]
    (μ : Measure P) (p : Sp → P) (R : Set P)
    {s C D : ℝ} (hs : 0 < s) (hD : 0 ≤ D)
    (hp : AEMeasurable (fun x => p (s • x)) unitMass)
    (bound : ∀ A : Set P, MeasurableSet A →
      V₃ (p ⁻¹' A ∩ ball (0 : Sp) s) ≤ ENNReal.ofReal C * μ A ∧
      μ (A ∩ R) ≤ ENNReal.ofReal D * V₃ (p ⁻¹' A ∩ ball (0 : Sp) s)) :
    ∃ c : ℝ, Measure.map (fun x => p (s • x)) unitMass ≤ ENNReal.ofReal c • μ ∧
      μ.restrict R ≤ ENNReal.ofReal c • Measure.map (fun x => p (s • x)) unitMass := by
  let b : ℝ := |(s ^ Module.finrank ℝ Sp)⁻¹|
  have hb : 0 < b := by unfold b; positivity
  let c := max (b*C) (D/b)
  have h₁ := ENNReal.ofReal_le_ofReal (show b*C ≤ c from le_max_left _ _)
  have h₂ := ENNReal.ofReal_le_ofReal (show D/b ≤ c from le_max_right _ _)
  rw [ENNReal.ofReal_mul hb.le] at h₁
  have he : ENNReal.ofReal (D/b) * ENNReal.ofReal b = ENNReal.ofReal D := by
    rw [← ENNReal.ofReal_mul (div_nonneg hD hb.le),div_mul_cancel₀ _ hb.ne']
  refine ⟨c,Measure.le_iff.mpr ?_,Measure.le_iff.mpr ?_⟩
  · intro A hA
    rw [Measure.map_apply_of_aemeasurable hp hA,scale_preimage p hs,Measure.smul_apply,
      smul_eq_mul]
    refine (mul_le_mul_of_nonneg_left (bound A hA).1 (show 0 ≤ ENNReal.ofReal b from bot_le)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₁ bot_le
  · intro A hA
    rw [Measure.restrict_apply hA,Measure.smul_apply,smul_eq_mul,
      Measure.map_apply_of_aemeasurable hp hA,scale_preimage p hs]
    refine (bound A hA).2.trans ?_
    rw [← he, mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ bot_le

/-- For a normalized regular chart, the coordinate density already has a
pointwise lower and upper bound. The inverse is needed only on its domain. -/
private theorem regular_comparison.{u} {P : Type u} [MeasurableSpace P]
    (μ : Measure P)
    (R : Set P) (hR : MeasurableSet R) (p : Sp → P) (coord : P → Sp)
    (ρ : Sp → ℝ) {s m M : ℝ} (hs : 0 < s) (hm : 0 < m) (hM : 0 ≤ M)
    (hρ : ∀ w ∈ ball (0:Sp) s, m ≤ ρ w ∧ ρ w ≤ M)
    (hmass : Measure.map coord (μ.restrict R) =
      (V₃.restrict (ball (0:Sp) s)).withDensity (fun w => ENNReal.ofReal (ρ w)))
    (hc : AEMeasurable coord (μ.restrict R))
    (hp : AEMeasurable p (V₃.restrict (ball (0:Sp) s)))
    (hinv : ∀ x ∈ R, p (coord x) = x)
    (hps : AEMeasurable (fun x => p (s • x)) unitMass) :
    ∃ c : ℝ, Measure.map (fun x => p (s • x)) unitMass ≤ ENNReal.ofReal c • μ ∧
      μ.restrict R ≤ ENNReal.ofReal c • Measure.map (fun x => p (s • x)) unitMass := by
  let V := V₃.restrict (ball (0:Sp) s)
  let ν := Measure.map coord (μ.restrict R)
  have hb : ∀ᵐ x ∂V, x ∈ ball (0:Sp) s := ae_restrict_mem isOpen_ball.measurableSet
  have hd : ν = V.withDensity (fun w => ENNReal.ofReal (ρ w)) := hmass
  have hlow : ENNReal.ofReal m • V ≤ ν := by
    rw [hd,← withDensity_const]
    exact withDensity_mono (hb.mono fun x hx => ENNReal.ofReal_le_ofReal (hρ x hx).1)
  have hhigh : ν ≤ ENNReal.ofReal M • V := by
    rw [hd,← withDensity_const]
    exact withDensity_mono (hb.mono fun x hx => ENNReal.ofReal_le_ofReal (hρ x hx).2)
  have hpν : AEMeasurable p ν := by
    rw [hd]
    exact hp.mono_ac (withDensity_absolutelyContinuous _ _)
  have he : Measure.map p ν = μ.restrict R := by
    unfold ν
    rw [AEMeasurable.map_map_of_aemeasurable hpν hc]
    have he' : p ∘ coord =ᵐ[μ.restrict R] id :=
      (ae_restrict_mem hR).mono fun x hx => hinv x hx
    rw [Measure.map_congr he',Measure.map_id]
  refine scaled_comparison μ p R (C := m⁻¹) (D := M) hs hM hps ?_
  intro A hA
  have hi : ν (p ⁻¹' A) = μ (A ∩ R) := by
    rw [← Measure.map_apply_of_aemeasurable hpν hA,he,Measure.restrict_apply hA]
  have hw : V (p ⁻¹' A) = V₃ (p ⁻¹' A ∩ ball (0:Sp) s) :=
    Measure.restrict_apply' isOpen_ball.measurableSet
  have h₁ := (Measure.le_iff'.mp hlow) (p ⁻¹' A)
  have h₂ := (Measure.le_iff'.mp hhigh) (p ⁻¹' A)
  rw [Measure.smul_apply,smul_eq_mul,hw,hi] at h₁ h₂
  refine ⟨?_,h₂⟩
  have hunit : ENNReal.ofReal m⁻¹ * ENNReal.ofReal m = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le),inv_mul_cancel₀ hm.ne',
      ENNReal.ofReal_one]
  calc
    _ = ENNReal.ofReal m⁻¹ * (ENNReal.ofReal m *
        V₃ (p ⁻¹' A ∩ ball (0:Sp) s)) := by rw [← mul_assoc,hunit,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (h₁.trans (measure_mono inter_subset_left)) bot_le

/-- A ball centred on the axis is saturated in the large arclength cover.
The whole-cover equality already gives both directions after restriction. -/
private theorem axis_comparison.{u} {P : Type u} [MeasurableSpace P]
    (μ : Measure P)
    (p : Sp → P) (W D : Set Sp) (V R : Set P) (n : ℕ)
    (hW : MeasurableSet W) (hD : MeasurableSet D) (hR : MeasurableSet R)
    (hWD : V₃.restrict W = V₃.restrict D) (hRV : R ⊆ V)
    (hdegree : ∀ A : Set P, MeasurableSet A →
      V₃ (p ⁻¹' A ∩ D) = (n:ℝ≥0∞) * μ (A ∩ V))
    (hn : 0 < n) {s : ℝ} (hs : 0 < s) (hb : ball (0:Sp) s ⊆ W)
    (hmem : ∀ x ∈ D, p x ∈ R ↔ x ∈ ball (0:Sp) s)
    (hp : AEMeasurable (fun x => p (s • x)) unitMass) :
    ∃ c : ℝ, Measure.map (fun x => p (s • x)) unitMass ≤ ENNReal.ofReal c • μ ∧
      μ.restrict R ≤ ENNReal.ofReal c • Measure.map (fun x => p (s • x)) unitMass := by
  refine scaled_comparison μ p R (C := (n:ℝ)) (D := 1) hs zero_le_one hp ?_
  intro A hA
  have he : V₃ (p ⁻¹' A ∩ ball (0:Sp) s) = (n:ℝ≥0∞) * μ (A ∩ R) := by
    have hpre : (p ⁻¹' A ∩ ball (0:Sp) s) ∩ D = p ⁻¹' (A ∩ R) ∩ D := by
      ext x
      exact ⟨fun h => ⟨⟨h.1.1,(hmem x h.2).mpr h.1.2⟩,h.2⟩,
        fun h => ⟨⟨h.1.1,(hmem x h.2).mp h.1.2⟩,h.2⟩⟩
    calc
      _ = (V₃.restrict W) (p ⁻¹' A ∩ ball (0:Sp) s) := by
        rw [Measure.restrict_apply' hW, inter_eq_self_of_subset_left
          (inter_subset_right.trans hb)]
      _ = (n:ℝ≥0∞) * μ (A ∩ R) := by
        rw [hWD,Measure.restrict_apply' hD,hpre,hdegree _ (hA.inter hR),
          inter_eq_self_of_subset_left (inter_subset_right.trans hRV)]
  rw [he,ENNReal.ofReal_natCast,ENNReal.ofReal_one,one_mul]
  exact ⟨mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) bot_le,
    le_mul_of_one_le_left' (by exact_mod_cast (show 1 ≤ n from hn))⟩

private abbrev basis3 := EuclideanSpace.basisFun (Fin 3) ℝ

section

variable {K : Representative} {n : ℕ}

private theorem small_gram (p : Complement K)
    (d : Sp →L[ℝ] TangentSpace (𝓡 3) p)
    (h : ∀ i j : Fin 3, |BoundaryConeMetric.tensor K (n:ℝ) p (d (basis3 i)) (d (basis3 j)) -
      (if i = j then 1 else 0)| ≤ 1/18) :
    ∀ v : Sp,
    let a := BoundaryConeMetric.tensor K (n:ℝ) p (d v) (d v)
    ‖v‖^2 ≤ 2*a ∧ a ≤ 2*‖v‖^2 := by
  intro v a
  let g := BoundaryConeMetric.tensor K (n:ℝ) p
  have hi (i : Fin 3) :
      |g (d (basis3 i)) (d v) - inner ℝ (basis3 i) v| ≤ 3 * ‖v‖ * (1/18) := by
    let R : Sp →L[ℝ] ℝ := (g (d (basis3 i))).comp d - innerSL ℝ (basis3 i)
    refine scalar_row_eval_le R v (1/18) ?_
    intro j
    change |g (d (basis3 i)) (d (basis3 j)) - inner ℝ (basis3 i) (basis3 j)| ≤ _
    rw [basis3.inner_eq_ite]
    exact h i j
  let S : Sp →L[ℝ] ℝ := (g (d v)).comp d - innerSL ℝ v
  have hS : ∀ i : Fin 3, |S (basis3 i)| ≤ 3 * ‖v‖ * (1/18) := by
    intro i
    change |g (d v) (d (basis3 i)) - inner ℝ v (basis3 i)| ≤ _
    have hsym : g (d v) (d (basis3 i)) = g (d (basis3 i)) (d v) :=
      patchedConeInner_symmetric K (n:ℝ) p (d v) (d (basis3 i))
    rw [hsym,real_inner_comm]
    exact hi i
  have he := scalar_row_eval_le S v _ hS
  change |a - inner ℝ v v| ≤ 3 * ‖v‖ * (3 * ‖v‖ * (1/18)) at he
  rw [real_inner_self_eq_norm_sq] at he
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  constructor <;> nlinarith only [h₁,h₂,sq_nonneg ‖v‖]

private theorem derivative_rows (hn : (n:ℝ) ≠ 0) (p : Complement K)
    (d : Sp →L[ℝ] TangentSpace (𝓡 3) p)
    (h : ∀ i j : Fin 3, |BoundaryConeMetric.tensor K (n:ℝ) p (d (basis3 i)) (d (basis3 j)) -
      (if i = j then 1 else 0)| ≤ 1/18) :
    (∀ v : Sp, ∃ c : Fin 3 → ℝ, d v = ∑ i, c i • row n p i ∧
      ∀ i, |c i| ≤ 2 * ‖v‖) ∧
    (∀ i : Fin 3, ∃ v : Sp, d v = row n p i ∧ ‖v‖ ≤ 2) := by
  have he := small_gram p d h
  have hi : Injective d := by
    intro v w hw
    have hh := (he (v-w)).1
    rw [map_sub,hw,sub_self,map_zero,mul_zero] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))))
  obtain ⟨F,_⟩ := actual_end_frame_equiv K n hn p
  let d' : Sp →ₗ[ℝ] Sp := F.symm.toLinearEquiv.toLinearMap.comp d.toLinearMap
  have hinj : Injective d' := F.symm.injective.comp hi
  have ho : Surjective d' := LinearMap.injective_iff_surjective.mp hinj
  constructor
  · intro v
    obtain ⟨c,hc⟩ := patchedConeFrameMap_surjective K hn 1 p (d v)
    refine ⟨c,?_,?_⟩
    · exact hc.symm.trans (patchedConeFrameMap_apply K n 1 p c)
    · intro i
      have hh := (he v).2
      rw [BoundaryConeMetric.tensor_apply,← hc,patchedConeFrameMap_inner K hn] at hh
      have hi : c i * c i ≤ ∑ j : Fin 3, c j * c j :=
        Finset.single_le_sum (fun j _ => mul_self_nonneg (c j)) (Finset.mem_univ i)
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs]
      nlinarith only [hi,hh,sq_nonneg ‖v‖]
  · intro i
    obtain ⟨v,hv⟩ := ho (F.symm (row n p i))
    have heq : d v = row n p i := F.symm.injective hv
    refine ⟨v,heq,?_⟩
    have hh := (he v).1
    rw [heq,BoundaryConeMetric.tensor_apply] at hh
    unfold row at hh
    rw [patchedConeFrame_inner K hn,ite_eq_left rfl] at hh
    nlinarith only [hh]

private theorem dilation_deriv (s : ℝ) (x v : Sp) :
    mfderiv 𝓘(ℝ,Sp) 𝓘(ℝ,Sp) (fun u : Sp => s • u) x v = s • v := by
  have hd : HasFDerivAt (fun u : Sp => s • u) (s • ContinuousLinearMap.id ℝ Sp) x :=
    (hasFDerivAt_id (𝕜 := ℝ) (x := x)).const_smul s
  rw [mfderiv_eq_fderiv,hd.fderiv]
  rfl

private theorem vel_dilation (p : Sp → Complement K) (s : ℝ) (x v : Sp)
    (hp : ContMDiffAt 𝓘(ℝ,Sp) (𝓡 3) ∞ p (s • x)) :
    vel (fun w => p (s • w)) x v = vel p (s • x) (s • v) := by
  have hs : ContDiff ℝ ∞ (fun w : Sp => s • w) :=
    (s • ContinuousLinearMap.id ℝ Sp).contDiff
  change mfderiv 𝓘(ℝ,Sp) (𝓡 3) (p ∘ fun w : Sp => s • w) x v =
    mfderiv 𝓘(ℝ,Sp) (𝓡 3) p (s • x) (s • v)
  rw [mfderiv_comp (f := fun w : Sp => s • w) x (hp.mdifferentiableAt (by simp))
    (hs.contMDiff.contMDiffAt.mdifferentiableAt (by simp))]
  exact congrArg (fun z : Sp => mfderiv 𝓘(ℝ,Sp) (𝓡 3) p (s • x) z)
    (dilation_deriv s x v)

end

theorem scaled_rows :
    ∀ {K : Representative} {n : ℕ}, (n:ℝ) ≠ 0 →
    ∀ (p : EuclideanSpace ℝ (Fin 3) → Complement K) (D : Set (EuclideanSpace ℝ (Fin 3)))
      {s : ℝ}, 0 < s →
    (∀ x ∈ D, ContMDiffAt 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ p (s • x)) →
    (∀ x ∈ D, ∀ i j : Fin 3,
      |BoundaryConeMetric.tensor K (n:ℝ) (p (s • x))
        (vel p (s • x) (EuclideanSpace.basisFun (Fin 3) ℝ i))
        (vel p (s • x) (EuclideanSpace.basisFun (Fin 3) ℝ j)) -
        (if i = j then 1 else 0)| ≤ 1/18) →
    ∃ C : ℝ, 0 ≤ C ∧ Forward n (fun w => p (s • w)) D C ∧
      Backward n (fun w => p (s • w)) D C := by
  intro K n hn p D s hs hp h
  let C := max (2*s) (s⁻¹*2)
  have hu := show 2*s ≤ C from le_max_left _ _
  have hl := show s⁻¹*2 ≤ C from le_max_right _ _
  have rows (x : Sp) (hx : x ∈ D) := derivative_rows hn (p (s • x))
    ((mfderiv 𝓘(ℝ,Sp) (𝓡 3) p (s • x)).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (s • x)).symm.toContinuousLinearMap) (h x hx)
  refine ⟨C,le_trans (show 0 ≤ 2*s by positivity) hu,?_,?_⟩
  · intro x hx v
    obtain ⟨c,he,hc⟩ := (rows x hx).1 (s • v)
    refine ⟨c,(vel_dilation p s x v (hp x hx)).trans he,?_⟩
    intro i
    refine (hc i).trans ?_
    rw [norm_smul,Real.norm_of_nonneg hs.le,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  · intro x hx i
    obtain ⟨v,hv,hb⟩ := (rows x hx).2 i
    refine ⟨s⁻¹ • v,?_,?_⟩
    · rw [vel_dilation p s x _ (hp x hx),smul_inv_smul₀ hs.ne']
      exact hv
    · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
      exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hs.le)).trans hl

private theorem checkedExpected :
  ∀ {K : Representative} {n : ℕ}, (n:ℝ) ≠ 0 →
    ∀ (p : EuclideanSpace ℝ (Fin 3) → Complement K) (D : Set (EuclideanSpace ℝ (Fin 3)))
      {s : ℝ}, 0 < s →
    (∀ x ∈ D, ContMDiffAt 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ p (s • x)) →
    (∀ x ∈ D, ∀ i j : Fin 3,
      |BoundaryConeMetric.tensor K (n:ℝ) (p (s • x))
        (vel p (s • x) (EuclideanSpace.basisFun (Fin 3) ℝ i))
        (vel p (s • x) (EuclideanSpace.basisFun (Fin 3) ℝ j)) -
        (if i = j then 1 else 0)| ≤ 1/18) →
    ∃ C : ℝ, 0 ≤ C ∧ Forward n (fun w => p (s • w)) D C ∧
      Backward n (fun w => p (s • w)) D C := scaled_rows

end KnotHolonomy.ProofExecution20261113.OriginalBothActualEndChartsRescaleTheMeasureAndVelocity
