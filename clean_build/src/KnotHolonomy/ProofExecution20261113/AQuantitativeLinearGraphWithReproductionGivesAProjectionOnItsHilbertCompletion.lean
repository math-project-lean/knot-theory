import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry

namespace KnotHolonomy.ProofExecution20261113.AQuantitativeLinearGraphWithReproductionGivesAProjectionOnItsHilbertCompletion

universe u v

private theorem graph_has_zero {Idx : Type u} {H : Type v}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (hIdx : Nonempty Idx)
    (U L : Idx → H)
    (combine : ∀ b c, ∀ t : ℝ, ∃ d, U d = U b + t • U c ∧ L d = L b + t • L c) :
    ∃ b, U b = 0 ∧ L b = 0 := by
  obtain ⟨b⟩ := hIdx
  obtain ⟨d, hU, hL⟩ := combine b b (-1)
  refine ⟨d, ?_, ?_⟩
  · simpa only [neg_smul, one_smul, add_neg_cancel] using hU
  · simpa only [neg_smul, one_smul, add_neg_cancel] using hL

private def graph_domain {Idx : Type u} {H : Type v}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (U L : Idx → H)
    (zeroPair : ∃ b, U b = 0 ∧ L b = 0)
    (combine : ∀ b c, ∀ t : ℝ, ∃ d, U d = U b + t • U c ∧ L d = L b + t • L c) :
    Submodule ℝ H where
  carrier := Set.range U
  zero_mem' := by
    obtain ⟨b, hU, _⟩ := zeroPair
    exact ⟨b, hU⟩
  add_mem' := by
    rintro _ _ ⟨b, rfl⟩ ⟨c, rfl⟩
    obtain ⟨d, hU, _⟩ := combine b c 1
    exact ⟨d, by simpa only [one_smul] using hU⟩
  smul_mem' := by
    rintro t _ ⟨b, rfl⟩
    obtain ⟨z, hZero, _⟩ := zeroPair
    obtain ⟨d, hU, _⟩ := combine z b t
    exact ⟨d, by simpa only [hZero, zero_add] using hU⟩

private theorem graph_has_linear_rule {Idx : Type u} {H : Type v}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (U L : Idx → H)
    (D : Submodule ℝ H) (hD : (D : Set H) = Set.range U)
    (zeroPair : ∃ b, U b = 0 ∧ L b = 0)
    (combine : ∀ b c, ∀ t : ℝ, ∃ d, U d = U b + t • U c ∧ L d = L b + t • L c)
    (bound : ∀ b c, ‖L b - L c‖ ≤ Real.sqrt 6 * ‖U b - U c‖) :
    ∃ F : D →ₗ[ℝ] H, ∀ b, ∀ hb : U b ∈ D, F ⟨U b, hb⟩ = L b := by
  have existsRepresentative (x : D) : ∃ b, U b = (x : H) := by
    have hx : (x : H) ∈ (D : Set H) := x.property
    rw [hD] at hx
    exact hx
  let represent (x : D) := Classical.choose (existsRepresentative x)
  have represent_eq (x : D) : U (represent x) = (x : H) :=
    Classical.choose_spec (existsRepresentative x)
  have value_eq (x : D) (b : Idx) (hb : U b = (x : H)) :
      L (represent x) = L b := by
    have h := bound (represent x) b
    rw [represent_eq x, hb, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  let F : D →ₗ[ℝ] H :=
    { toFun := fun x => L (represent x)
      map_add' := by
        intro x y
        obtain ⟨d, hU, hL⟩ := combine (represent x) (represent y) 1
        have hd : U d = ((x + y : D) : H) := by
          simpa only [one_smul, represent_eq, Submodule.coe_add] using hU
        exact (value_eq (x + y) d hd).trans (by simpa only [one_smul] using hL)
      map_smul' := by
        intro t x
        obtain ⟨z, hZeroU, hZeroL⟩ := zeroPair
        obtain ⟨d, hU, hL⟩ := combine z (represent x) t
        have hd : U d = ((t • x : D) : H) := by
          simpa only [hZeroU, zero_add, represent_eq, Submodule.coe_smul] using hU
        exact (value_eq (t • x) d hd).trans (by
          simpa only [hZeroL, zero_add, RingHom.id_apply] using hL) }
  exact ⟨F, fun b hb => value_eq ⟨U b, hb⟩ b rfl⟩

private theorem closure_inclusion_dense {H : Type v}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (D : Submodule ℝ H) :
    DenseRange (D.inclusion D.le_topologicalClosure) := by
  intro x
  rw [closure_subtype]
  apply closure_mono _ x.property
  intro y hy
  let d : D := ⟨y, hy⟩
  exact ⟨D.inclusion D.le_topologicalClosure d, ⟨d, rfl⟩, rfl⟩

private theorem graph_extension_range {Idx : Type u} {H : Type v}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (U L : Idx → H)
    (reproduce : ∀ b, ∃ c, U c = L b ∧ L c = L b)
    (R : H →L[ℝ] H) (onGraph : ∀ b, R (U b) = L b)
    (factors : ∀ x, ∃ y ∈ closure (Set.range U), R x = R y) :
    Set.range R = closure (Set.range L) ∧ ∀ x, R (R x) = R x := by
  have sendsClosure :
      closure (Set.range U) ⊆ R ⁻¹' closure (Set.range L) := by
    apply closure_minimal _ (isClosed_closure.preimage R.continuous)
    rintro _ ⟨b, rfl⟩
    change R (U b) ∈ closure (Set.range L)
    rw [onGraph b]
    exact subset_closure ⟨b, rfl⟩
  have fixesClosure : closure (Set.range L) ⊆ {x | R x = x} := by
    apply closure_minimal _ (isClosed_eq R.continuous continuous_id)
    rintro _ ⟨b, rfl⟩
    obtain ⟨c, hU, hL⟩ := reproduce b
    change R (L b) = L b
    calc
      R (L b) = R (U c) := congrArg R hU.symm
      _ = L c := onGraph c
      _ = L b := hL
  have range_eq : Set.range R = closure (Set.range L) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy, heq⟩ := factors x
      rw [heq]
      exact sendsClosure hy
    · intro x hx
      exact ⟨x, fixesClosure hx⟩
  refine ⟨range_eq, fun x => fixesClosure ?_⟩
  rw [← range_eq]
  exact ⟨x, rfl⟩


theorem a_quantitative_linear_graph_reproducing_its_values_extends_to_a_bounded_idempotent_with_exact_range :
  ∀ (Idx : Type u) (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
    Nonempty Idx → ∀ U L : Idx → H,
      (∀ b c, ∀ t : ℝ, ∃ d, U d = U b + t • U c ∧ L d = L b + t • L c) →
      (∀ b, ∃ c, U c = L b ∧ L c = L b) →
      (∀ b c, ‖L b - L c‖ ≤ Real.sqrt 6 * ‖U b - U c‖ ∧
        ‖(U b - L b) - (U c - L c)‖ ≤ Real.sqrt 2 * ‖U b - U c‖) →
      ∃ R : H →L[ℝ] H, ‖R‖ ≤ Real.sqrt 6 ∧
      (∀ b, R (U b) = L b) ∧
      (∀ x, R (R x) = R x) ∧
      Set.range R = closure (Set.range L) ∧
      (∀ x ∈ closure (Set.range U), ‖x - R x‖ ≤ Real.sqrt 2 * ‖x‖ ∧
        x - R x ∈ closure (Set.range U)) := by
  intro Idx H _ _ _ hIdx U L combine reproduce bound
  obtain ⟨z, hzU, hzL⟩ := graph_has_zero hIdx U L combine
  have zeroPair : ∃ b, U b = 0 ∧ L b = 0 := ⟨z, hzU, hzL⟩
  let D := graph_domain U L zeroPair combine
  have hD : (D : Set H) = Set.range U := rfl
  obtain ⟨F, graph_eq⟩ :=
    graph_has_linear_rule U L D hD zeroPair combine (fun b c => (bound b c).1)
  let A := D.topologicalClosure
  have hA : (A : Set H) = closure (Set.range U) := by
    rw [Submodule.topologicalClosure_coe, hD]
  let : CompleteSpace A := D.isClosed_topologicalClosure.isComplete.completeSpace_coe
  let inc : D →ₗ[ℝ] A := D.inclusion D.le_topologicalClosure
  have denseInc : DenseRange inc := closure_inclusion_dense D
  have boundF (d : D) : ‖F d‖ ≤ Real.sqrt 6 * ‖inc d‖ := by
    have hd : (d : H) ∈ Set.range U := by
      rw [← hD]
      exact d.property
    obtain ⟨b, hb⟩ := hd
    have hbD : U b ∈ D := by rw [hb]; exact d.property
    have hSub : d = ⟨U b, hbD⟩ := Subtype.ext hb.symm
    change ‖F d‖ ≤ Real.sqrt 6 * ‖(d : H)‖
    rw [hSub, graph_eq b]
    simpa only [hzU, hzL, sub_zero] using (bound b z).1

  let P : A →L[ℝ] H := F.extendOfNorm inc
  have boundP (a : A) : ‖P a‖ ≤ Real.sqrt 6 * ‖a‖ :=
    LinearMap.norm_extendOfNorm_apply_le denseInc _ boundF a
  let Q : H →L[ℝ] A := A.orthogonalProjectionOnto
  let R : H →L[ℝ] H := P.comp Q
  have restrictToClosure (a : A) : R (a : H) = P a := by
    change P (A.orthogonalProjectionOnto (a : H)) = P a
    rw [A.orthogonalProjectionOnto_mem_subspace_eq_self]
  have onGraph (b : Idx) : R (U b) = L b := by
    have hb : U b ∈ D := ⟨b, rfl⟩
    let d : D := ⟨U b, hb⟩
    calc
      R (U b) = P (inc d) := restrictToClosure (inc d)
      _ = F d := LinearMap.extendOfNorm_eq denseInc ⟨Real.sqrt 6, boundF⟩ d
      _ = L b := graph_eq b hb

  have boundR : ‖R‖ ≤ Real.sqrt 6 := by
    apply R.opNorm_le_bound (Real.sqrt_nonneg _)
    intro x
    change ‖P (Q x)‖ ≤ Real.sqrt 6 * ‖x‖
    exact (boundP (Q x)).trans
      (mul_le_mul_of_nonneg_left (A.norm_orthogonalProjectionOnto_apply_le x) (Real.sqrt_nonneg _))
  have factors (x : H) : ∃ y ∈ closure (Set.range U), R x = R y := by
    refine ⟨(Q x : H), ?_, (restrictToClosure (Q x)).symm⟩
    rw [← hA]
    exact (Q x).property
  obtain ⟨rangeR, idemR⟩ := graph_extension_range U L reproduce R onGraph factors

  have residualClosed : IsClosed {x : H | ‖x - R x‖ ≤ Real.sqrt 2 * ‖x‖} :=
    isClosed_le (continuous_id.sub R.continuous).norm (continuous_const.mul continuous_norm)
  have residualOnClosure : closure (Set.range U) ⊆ {x : H | ‖x - R x‖ ≤ Real.sqrt 2 * ‖x‖} := by
    apply closure_minimal _ residualClosed
    rintro _ ⟨b, rfl⟩
    change ‖U b - R (U b)‖ ≤ Real.sqrt 2 * ‖U b‖
    rw [onGraph b]
    simpa only [hzU, hzL, sub_zero] using (bound b z).2
  have imageInDomain : Set.range L ⊆ Set.range U := by
    rintro _ ⟨b, rfl⟩
    obtain ⟨c, hU, _⟩ := reproduce b
    exact ⟨c, hU⟩
  refine ⟨R, boundR, onGraph, idemR, rangeR, fun x hx => ⟨residualOnClosure hx, ?_⟩⟩
  have hRx : R x ∈ closure (Set.range U) :=
    closure_mono imageInDomain (rangeR ▸ (show R x ∈ Set.range R from ⟨x, rfl⟩))
  rw [← hA] at hx hRx ⊢
  exact A.sub_mem hx hRx

end KnotHolonomy.ProofExecution20261113.AQuantitativeLinearGraphWithReproductionGivesAProjectionOnItsHilbertCompletion
