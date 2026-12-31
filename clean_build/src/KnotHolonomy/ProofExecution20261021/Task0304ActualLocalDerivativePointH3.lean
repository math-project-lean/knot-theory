import KnotHolonomy.ProofExecution20261021.Task0304ActualEuclideanRelativeH3
import KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Homotopy.Affine
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Actual local derivative comparison on canonical rational point-pair H3.
Complete source-only draft. No Lean/native elaboration or kernel claim. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair
open private M661Internal.actual_higher_homology_zero_of_contractible
  from KnotHolonomy.ProofExecution20261021.Task0304ActualEuclideanRelativeH3

namespace M780AnalyticSupport

private abbrev AnalyticE3 := EuclideanSpace ℝ (Fin 3)

/-- A genuine lower norm bound for the straight interpolation, obtained from
the derivative remainder and the actual inverse operator norm. -/
private theorem actual_local_affine_interpolation_norm_lower
    (F : AnalyticE3 → AnalyticE3) (a : AnalyticE3)
    (A : AnalyticE3 ≃L[ℝ] AnalyticE3)
    (hF : HasFDerivAt F (A : AnalyticE3 →L[ℝ] AnalyticE3) a) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ m : ℝ, 0 < m ∧
      ∀ y : AnalyticE3, dist y a < ρ → ∀ t : unitInterval,
        (m / 2) * ‖y - a‖ ≤
          ‖((1 - (t : ℝ)) • F y +
              (t : ℝ) • (F a + A (y - a))) - F a‖ := by
  let C : ℝ := ‖(A.symm : AnalyticE3 →L[ℝ] AnalyticE3)‖
  have hC : 0 < C := by
    simpa only [C] using A.norm_symm_pos
  let m : ℝ := C⁻¹
  have hm : 0 < m := inv_pos.mpr hC
  have hLower (v : AnalyticE3) : m * ‖v‖ ≤ ‖A v‖ := by
    have hInv : ‖v‖ ≤ C * ‖A v‖ := by
      simpa [C] using
        (ContinuousLinearMap.bound_of_antilipschitz
          (A : AnalyticE3 →L[ℝ] AnalyticE3) A.antilipschitz v)
    apply (mul_le_mul_iff_right₀ hC).mp
    calc
      C * (m * ‖v‖) = ‖v‖ := by
        dsimp only [m]
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hC), one_mul]
      _ ≤ C * ‖A v‖ := hInv
  have hsmall :
      Filter.Eventually
        (fun y => ‖F y - F a - A (y - a)‖ ≤ (m / 2) * ‖y - a‖) (nhds a) :=
    hF.isLittleO.bound (half_pos hm)
  obtain ⟨ρ, hρ, hρbound⟩ := Metric.eventually_nhds_iff.mp hsmall
  refine ⟨ρ, hρ, m, hm, ?_⟩
  intro y hy t
  let v : AnalyticE3 := y - a
  let R : AnalyticE3 := F y - F a - A v
  let H : AnalyticE3 :=
    (1 - (t : ℝ)) • F y + (t : ℝ) • (F a + A v)
  change (m / 2) * ‖v‖ ≤ ‖H - F a‖
  have hR : ‖R‖ ≤ (m / 2) * ‖v‖ := hρbound hy
  have ht0 : 0 ≤ (t : ℝ) := t.property.1
  have ht1 : (t : ℝ) ≤ 1 := t.property.2
  have hs0 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr ht1
  have hs1 : 1 - (t : ℝ) ≤ 1 := sub_le_self 1 ht0
  have hscaled :
      ‖(1 - (t : ℝ)) • R‖ ≤ (m / 2) * ‖v‖ := by
    calc
      ‖(1 - (t : ℝ)) • R‖ =
          (1 - (t : ℝ)) * ‖R‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      _ ≤ 1 * ‖R‖ := mul_le_mul_of_nonneg_right hs1 (norm_nonneg R)
      _ = ‖R‖ := one_mul _
      _ ≤ (m / 2) * ‖v‖ := hR
  have hidentity :
      H - F a = A v + (1 - (t : ℝ)) • R := by
    dsimp only [H, R]
    simp only [sub_smul, one_smul, smul_add, smul_sub]
    abel
  have htriangle :
      ‖A v‖ ≤ ‖H - F a‖ + ‖(1 - (t : ℝ)) • R‖ := by
    calc
      ‖A v‖ = ‖(H - F a) - (1 - (t : ℝ)) • R‖ := by
        rw [hidentity, add_sub_cancel_right]
      _ ≤ ‖H - F a‖ + ‖(1 - (t : ℝ)) • R‖ := norm_sub_le _ _
  have hlinear := hLower v
  nlinarith

/-- The actual affine-endpoint straight interpolation avoids the base image
on a punctured source ball. No lower-bound or homotopy provider is assumed. -/
private theorem actual_local_affine_interpolation_ne_base
    (F : AnalyticE3 → AnalyticE3) (a : AnalyticE3)
    (A : AnalyticE3 ≃L[ℝ] AnalyticE3)
    (hF : HasFDerivAt F (A : AnalyticE3 →L[ℝ] AnalyticE3) a) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ y : AnalyticE3, dist y a < ρ → ∀ t : unitInterval, y ≠ a →
        (1 - (t : ℝ)) • F y +
          (t : ℝ) • (F a + A (y - a)) ≠ F a := by
  obtain ⟨ρ, hρ, m, hm, hbound⟩ :=
    actual_local_affine_interpolation_norm_lower F a A hF
  refine ⟨ρ, hρ, ?_⟩
  intro y hy t hya heq
  have hnorm : 0 < ‖y - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hya)
  have hpositive : 0 < (m / 2) * ‖y - a‖ :=
    mul_pos (half_pos hm) hnorm
  have hbound' := hbound y hy t
  rw [heq, sub_self, norm_zero] at hbound'
  exact (not_le_of_gt hpositive) hbound'

end M780AnalyticSupport

namespace M780PairLESInternal

private abbrev m780_qR : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)

private abbrev m780_qChains : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj m780_qR.{u}

private abbrev m780_pointPair (X : Type u) [TopologicalSpace X] (x : X) :
    SSetPair.{u} :=
  actualSingularPair X (Set.ofPred (fun z : X => z ≠ x))

/-- The literal map between the two punctured subtypes. -/
private def m780_puncturedMap
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (p : Y) (f : ContinuousMap X Y)
    (hf : ∀ z : X, z ≠ x → f z ≠ p) :
    TopCat.of ↥(Set.ofPred (fun z : X => z ≠ x)) ⟶
      TopCat.of ↥(Set.ofPred (fun z : Y => z ≠ p)) :=
  TopCat.ofHom ⟨fun z => ⟨f z.val, hf z.val z.property⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk
      (fun z => hf z.val z.property)⟩

private theorem m780_puncturedMap_inclusion
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (p : Y) (f : ContinuousMap X Y)
    (hf : ∀ z : X, z ≠ x → f z ≠ p) :
    m780_puncturedMap x p f hf ≫
        actualSubsetInclusion Y (Set.ofPred (fun z : Y => z ≠ p)) =
      actualSubsetInclusion X (Set.ofPred (fun z : X => z ≠ x)) ≫
        TopCat.ofHom f := by
  ext z
  rfl

/-- The actual morphism of the two original singular pairs. -/
private def m780_pointPairMap
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (p : Y) (f : ContinuousMap X Y)
    (hf : ∀ z : X, z ≠ x → f z ≠ p) :
    m780_pointPair X x ⟶ m780_pointPair Y p := by
  refine SSetPair.homMk
    (X := m780_pointPair X x) (Y := m780_pointPair Y p)
    (TopCat.toSSet.map (m780_puncturedMap x p f hf))
    (TopCat.toSSet.map (TopCat.ofHom f)) ?_
  change
    TopCat.toSSet.map (m780_puncturedMap x p f hf) ≫
        TopCat.toSSet.map
          (actualSubsetInclusion Y (Set.ofPred (fun z : Y => z ≠ p))) =
      TopCat.toSSet.map
          (actualSubsetInclusion X (Set.ofPred (fun z : X => z ≠ x))) ≫
        TopCat.toSSet.map (TopCat.ofHom f)
  rw [← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_comp,
    m780_puncturedMap_inclusion]

private noncomputable def m780_pointRelativeChainMap
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (p : Y) (f : ContinuousMap X Y)
    (hf : ∀ z : X, z ≠ x → f z ≠ p) :
    (m780_pointPair X x).chainComplex (C := ModuleCat.{u} ℚ) m780_qR.{u} ⟶
      (m780_pointPair Y p).chainComplex (C := ModuleCat.{u} ℚ) m780_qR.{u} :=
  SSetPair.chainComplexMap (C := ModuleCat.{u} ℚ)
    (m780_pointPairMap x p f hf) m780_qR.{u}

/-- Canonical quotient normalization, obtained from the actual natural transformation π. -/
private theorem m780_pointRelativeChainMap_quotient
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (p : Y) (f : ContinuousMap X Y)
    (hf : ∀ z : X, z ≠ x → f z ≠ p) :
    (m780_pointPair X x).chainComplexπ (C := ModuleCat.{u} ℚ) m780_qR.{u} ≫
        m780_pointRelativeChainMap x p f hf =
      m780_qChains.{u}.map (TopCat.ofHom f) ≫
        (m780_pointPair Y p).chainComplexπ (C := ModuleCat.{u} ℚ) m780_qR.{u} := by
  exact (((SSetPair.chainComplexFunctorπ (ModuleCat.{u} ℚ)).app m780_qR.{u}).naturality
    (m780_pointPairMap x p f hf)).symm

/-- This SES map permits different source and target ambient spaces. -/
private noncomputable def m780_pointPairSESMap
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (p : Y) (f : ContinuousMap X Y)
    (hf : ∀ z : X, z ≠ x → f z ≠ p) :
    (m780_pointPair X x).chainComplexShortComplex (C := ModuleCat.{u} ℚ) m780_qR.{u} ⟶
      (m780_pointPair Y p).chainComplexShortComplex (C := ModuleCat.{u} ℚ) m780_qR.{u} :=
  { τ₁ := m780_qChains.{u}.map (m780_puncturedMap x p f hf)
    τ₂ := m780_qChains.{u}.map (TopCat.ofHom f)
    τ₃ := m780_pointRelativeChainMap x p f hf
    comm₁₂ := by
      change
        m780_qChains.{u}.map (m780_puncturedMap x p f hf) ≫
            m780_qChains.{u}.map
              (actualSubsetInclusion Y (Set.ofPred (fun z : Y => z ≠ p))) =
          m780_qChains.{u}.map
              (actualSubsetInclusion X (Set.ofPred (fun z : X => z ≠ x))) ≫
            m780_qChains.{u}.map (TopCat.ofHom f)
      rw [← m780_qChains.{u}.map_comp, ← m780_qChains.{u}.map_comp,
        m780_puncturedMap_inclusion]
    comm₂₃ := by
      change
        m780_qChains.{u}.map (TopCat.ofHom f) ≫
            (m780_pointPair Y p).chainComplexπ (C := ModuleCat.{u} ℚ) m780_qR.{u} =
          (m780_pointPair X x).chainComplexπ (C := ModuleCat.{u} ℚ) m780_qR.{u} ≫
            m780_pointRelativeChainMap x p f hf
      exact (m780_pointRelativeChainMap_quotient x p f hf).symm }

private theorem m780_pointRelativeChainMap_h3_eq
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (p : Y) (f g : ContinuousMap X Y)
    (hf : ∀ z : X, z ≠ x → f z ≠ p)
    (hg : ∀ z : X, z ≠ x → g z ≠ p)
    (H : TopCat.Homotopy (m780_puncturedMap x p f hf)
      (m780_puncturedMap x p g hg))
    (hY3 : IsZero ((m780_qChains.{u}.obj (TopCat.of Y)).homology 3)) :
    HomologicalComplex.homologyMap (m780_pointRelativeChainMap x p f hf) 3 =
      HomologicalComplex.homologyMap (m780_pointRelativeChainMap x p g hg) 3 := by
  let PX := m780_pointPair X x
  let PY := m780_pointPair Y p
  let hSX := PX.shortExact_chainComplexShortComplex (A := ModuleCat.{u} ℚ) m780_qR.{u}
  let hSY := PY.shortExact_chainComplexShortComplex (A := ModuleCat.{u} ℚ) m780_qR.{u}
  let δX := PX.homologyδ (A := ModuleCat.{u} ℚ) m780_qR.{u} 3 2 (by decide)
  let δY := PY.homologyδ (A := ModuleCat.{u} ℚ) m780_qR.{u} 3 2 (by decide)
  have hMono : Mono δY := hSY.mono_δ 3 2 (by decide) hY3
  letI : Mono δY := hMono
  have hNatf := HomologicalComplex.HomologySequence.δ_naturality
    (C := ModuleCat.{u} ℚ) (m780_pointPairSESMap x p f hf) hSX hSY 3 2 (by decide)
  have hNatg := HomologicalComplex.HomologySequence.δ_naturality
    (C := ModuleCat.{u} ℚ) (m780_pointPairSESMap x p g hg) hSX hSY 3 2 (by decide)
  change δX ≫ HomologicalComplex.homologyMap
      (m780_qChains.{u}.map (m780_puncturedMap x p f hf)) 2 =
    HomologicalComplex.homologyMap (m780_pointRelativeChainMap x p f hf) 3 ≫ δY at hNatf
  change δX ≫ HomologicalComplex.homologyMap
      (m780_qChains.{u}.map (m780_puncturedMap x p g hg)) 2 =
    HomologicalComplex.homologyMap (m780_pointRelativeChainMap x p g hg) 3 ≫ δY at hNatg
  have hPunct : HomologicalComplex.homologyMap
      (m780_qChains.{u}.map (m780_puncturedMap x p f hf)) 2 =
    HomologicalComplex.homologyMap
      (m780_qChains.{u}.map (m780_puncturedMap x p g hg)) 2 :=
    H.congr_homologyMap_singularChainComplexFunctor m780_qR.{u} 2
  apply (cancel_mono δY).1
  calc
    HomologicalComplex.homologyMap (m780_pointRelativeChainMap x p f hf) 3 ≫ δY =
        δX ≫ HomologicalComplex.homologyMap
          (m780_qChains.{u}.map (m780_puncturedMap x p f hf)) 2 := hNatf.symm
    _ = δX ≫ HomologicalComplex.homologyMap
          (m780_qChains.{u}.map (m780_puncturedMap x p g hg)) 2 :=
      congrArg (fun k => δX ≫ k) hPunct
    _ = HomologicalComplex.homologyMap (m780_pointRelativeChainMap x p g hg) 3 ≫ δY := hNatg

/-- Main-facing private result. Center equalities are retained explicitly;
puncture preservation and punctured homotopy do the relative algebraic work. -/
private theorem m780_point_pair_h3_equality
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (p : Y) (f g : ContinuousMap X Y)
    (_hfCenter : f x = p) (_hgCenter : g x = p)
    (hf : ∀ z : X, z ≠ x → f z ≠ p)
    (hg : ∀ z : X, z ≠ x → g z ≠ p)
    (H : TopCat.Homotopy (m780_puncturedMap x p f hf)
      (m780_puncturedMap x p g hg))
    (hY3 : IsZero ((m780_qChains.{u}.obj (TopCat.of Y)).homology 3)) :
    ∃ (Fe FL :
        (actualSingularPair X (Set.ofPred (fun z : X => z ≠ x))).chainComplex
            (C := ModuleCat.{u} ℚ) m780_qR.{u} ⟶
          (actualSingularPair Y (Set.ofPred (fun z : Y => z ≠ p))).chainComplex
            (C := ModuleCat.{u} ℚ) m780_qR.{u}),
      (actualSingularPair X (Set.ofPred (fun z : X => z ≠ x))).chainComplexπ
          (C := ModuleCat.{u} ℚ) m780_qR.{u} ≫ Fe =
        m780_qChains.{u}.map (TopCat.ofHom f) ≫
          (actualSingularPair Y (Set.ofPred (fun z : Y => z ≠ p))).chainComplexπ
            (C := ModuleCat.{u} ℚ) m780_qR.{u} ∧
      (actualSingularPair X (Set.ofPred (fun z : X => z ≠ x))).chainComplexπ
          (C := ModuleCat.{u} ℚ) m780_qR.{u} ≫ FL =
        m780_qChains.{u}.map (TopCat.ofHom g) ≫
          (actualSingularPair Y (Set.ofPred (fun z : Y => z ≠ p))).chainComplexπ
            (C := ModuleCat.{u} ℚ) m780_qR.{u} ∧
      HomologicalComplex.homologyMap Fe 3 = HomologicalComplex.homologyMap FL 3 := by
  refine ⟨m780_pointRelativeChainMap x p f hf,
    m780_pointRelativeChainMap x p g hg,
    m780_pointRelativeChainMap_quotient x p f hf,
    m780_pointRelativeChainMap_quotient x p g hg, ?_⟩
  exact m780_pointRelativeChainMap_h3_eq x p f g hf hg H hY3

end M780PairLESInternal

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualLocalDerivativePointH3

theorem actual_local_derivative_point_h3_comparison :
let E := EuclideanSpace ℝ (Fin 3)
let Y : Type u := ULift.{u} E
let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
∀ (e : OpenPartialHomeomorph Y Y) (x : Y), x ∈ e.source →
let F : E → E := fun z => (e (ULift.up z)).down
∀ (A : E ≃L[ℝ] E), ContDiffAt ℝ 1 F x.down →
  (A : E →L[ℝ] E) = fderiv ℝ F x.down →
∃ (r : ℝ) (hr : 0 < r),
  let B : Set Y := Set.ofPred (fun y : Y => dist y.down x.down < r)
  ∃ hB : B ⊆ e.source,
  let AB : Set ↥B := Set.ofPred (fun y : ↥B => y.val ≠ x)
  let AT : Set Y := Set.ofPred (fun y : Y => y ≠ e x)
  let PB := KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair ↥B AB
  let PT := KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair Y AT
  let fE : TopCat.of ↥B ⟶ TopCat.of Y := TopCat.ofHom
    ⟨fun y : ↥B => e y.val,
      e.continuousOn.comp_continuous continuous_subtype_val (fun y => hB y.property)⟩
  let fL : TopCat.of ↥B ⟶ TopCat.of Y := TopCat.ofHom
    ⟨fun y : ↥B => ULift.up ((e x).down + A (y.val.down - x.down)),
      continuous_uliftUp.comp (continuous_const.add
        (A.continuous.comp ((continuous_uliftDown.comp continuous_subtype_val).sub continuous_const)))⟩
  ∃ (Fe FL : PB.chainComplex (C := ModuleCat.{u} ℚ) R ⟶
      PT.chainComplex (C := ModuleCat.{u} ℚ) R),
    PB.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ Fe =
      C.map fE ≫ PT.chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
    PB.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ FL =
      C.map fL ≫ PT.chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
    HomologicalComplex.homologyMap Fe 3 = HomologicalComplex.homologyMap FL 3 := by
  dsimp only
  intro e x hx A hC1 hA
  let E := EuclideanSpace ℝ (Fin 3)
  let Y : Type u := ULift.{u} E
  let F : E → E := fun z => (e (ULift.up z)).down
  have hF : HasFDerivAt F (A : E →L[ℝ] E) x.down := by
    rw [hA]
    exact hC1.differentiableAt_one.hasFDerivAt
  obtain ⟨ρ, hρ, hAvoidρ⟩ :=
    M780AnalyticSupport.actual_local_affine_interpolation_ne_base F x.down A hF
  have hSource : ULift.up ⁻¹' e.source ∈ nhds x.down := by
    apply (e.open_source.preimage continuous_uliftUp).mem_nhds
    simpa using hx
  obtain ⟨s, hs, hsSource⟩ := Metric.mem_nhds_iff.mp hSource
  let r : ℝ := min ρ s
  have hr : 0 < r := lt_min hρ hs
  let B : Set Y := Set.ofPred (fun y : Y => dist y.down x.down < r)
  have hB : B ⊆ e.source := by
    intro y hy
    have hyd : dist y.down x.down < s :=
      lt_of_lt_of_le hy (min_le_right ρ s)
    have hys : ULift.up y.down ∈ e.source := hsSource hyd
    simpa using hys
  let xB : ↥B := ⟨x, by change dist x.down x.down < r; simpa using hr⟩
  let f : ContinuousMap ↥B Y :=
    ⟨fun y : ↥B => e y.val,
      e.continuousOn.comp_continuous continuous_subtype_val (fun y => hB y.property)⟩
  let g : ContinuousMap ↥B Y :=
    ⟨fun y : ↥B => ULift.up ((e x).down + A (y.val.down - x.down)),
      continuous_uliftUp.comp (continuous_const.add
        (A.continuous.comp ((continuous_uliftDown.comp continuous_subtype_val).sub continuous_const)))⟩
  have hfCenter : f xB = e x := rfl
  have hgCenter : g xB = e x := by
    apply ULift.ext
    change (e x).down + A (x.down - x.down) = (e x).down
    simp
  have hAvoid (t : unitInterval) (y : ↥B) (hy : y ≠ xB) :
      (1 - (t : ℝ)) • (f y).down + (t : ℝ) • (g y).down ≠ (e x).down := by
    have hdown : y.val.down ≠ x.down := by
      intro heq
      apply hy
      apply Subtype.ext
      exact ULift.ext heq
    have hyr : dist y.val.down x.down < ρ :=
      lt_of_lt_of_le y.property (min_le_left ρ s)
    change (1 - (t : ℝ)) • (e y.val).down +
      (t : ℝ) • ((e x).down + A (y.val.down - x.down)) ≠ (e x).down
    simpa only [F, ULift.up_down] using hAvoidρ y.val.down hyr t hdown
  have hfPunct : ∀ y : ↥B, y ≠ xB → f y ≠ e x := by
    intro y hy heq
    apply hAvoid 0 y hy
    simpa using congrArg ULift.down heq
  have hgPunct : ∀ y : ↥B, y ≠ xB → g y ≠ e x := by
    intro y hy heq
    apply hAvoid 1 y hy
    simpa using congrArg ULift.down heq
  let D : Set ↥B := Set.ofPred (fun y : ↥B => y ≠ xB)
  let H : TopCat.Homotopy
      (M780PairLESInternal.m780_puncturedMap xB (e x) f hfPunct)
      (M780PairLESInternal.m780_puncturedMap xB (e x) g hgPunct) :=
    { toFun := fun z =>
        ⟨ULift.up ((1 - (z.1 : ℝ)) • (f z.2.val).down +
          (z.1 : ℝ) • (g z.2.val).down), by
          intro heq
          exact hAvoid z.1 z.2.val z.2.property (congrArg ULift.down heq)⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        have ht : Continuous (fun z : unitInterval × ↥D => (z.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hfD : Continuous (fun z : unitInterval × ↥D => (f z.2.val).down) :=
          continuous_uliftDown.comp
            (f.continuous.comp (continuous_subtype_val.comp continuous_snd))
        have hgD : Continuous (fun z : unitInterval × ↥D => (g z.2.val).down) :=
          continuous_uliftDown.comp
            (g.continuous.comp (continuous_subtype_val.comp continuous_snd))
        exact continuous_uliftUp.comp
          (((continuous_const.sub ht).smul hfD).add (ht.smul hgD))
      map_zero_left := by
        intro z
        apply Subtype.ext
        change ULift.up ((1 - (0 : ℝ)) • (f z.val).down +
          (0 : ℝ) • (g z.val).down) = f z.val
        simp only [sub_zero, one_smul, zero_smul, add_zero]
        exact ULift.up_down _
      map_one_left := by
        intro z
        apply Subtype.ext
        change ULift.up ((1 - (1 : ℝ)) • (f z.val).down +
          (1 : ℝ) • (g z.val).down) = g z.val
        simp only [sub_self, zero_smul, one_smul, zero_add]
        exact ULift.up_down _ }
  letI : ContractibleSpace Y :=
    (Homeomorph.ulift : Y ≃ₜ E).contractibleSpace
  have hY3 : IsZero
      ((M780PairLESInternal.m780_qChains.{u}.obj (TopCat.of Y)).homology 3) := by
    exact M661Internal.actual_higher_homology_zero_of_contractible Y 3 (by decide)
  have hMaps := M780PairLESInternal.m780_point_pair_h3_equality
    xB (e x) f g hfCenter hgCenter hfPunct hgPunct H hY3
  have hAB : Set.ofPred (fun y : ↥B => y ≠ xB) =
      Set.ofPred (fun y : ↥B => y.val ≠ x) := by
    ext y
    change (y ≠ xB) ↔ (y.val ≠ x)
    constructor
    · intro hy heq
      apply hy
      exact Subtype.ext heq
    · intro hy heq
      apply hy
      exact congrArg Subtype.val heq
  refine ⟨r, hr, hB, ?_⟩
  rw [hAB] at hMaps
  simpa only [f, g] using hMaps

end KnotHolonomy.ProofExecution20261021.Task0304ActualLocalDerivativePointH3
