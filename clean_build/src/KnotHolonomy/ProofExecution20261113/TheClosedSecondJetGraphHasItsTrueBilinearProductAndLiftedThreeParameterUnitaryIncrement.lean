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

namespace KnotHolonomy.ProofExecution20261113.TheClosedSecondJetGraphHasItsTrueBilinearProductAndLiftedThreeParameterUnitaryIncrement

universe u

/-- The graph equations are preserved by both real linear operations. -/
private def graphSubmodule
    {K H : Type u} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : Set (C(K, ℝ) × H)) (L : H →L[ℝ] C(K, ℝ))
    (R : H →L[ℝ] H) (m : C(K, ℝ) →L[ℝ] ℝ)
    (hT : ∀ q : C(K, ℝ) × H, q ∈ T ↔
      R q.2 = q.2 ∧ q.1 = L q.2 + ContinuousMap.const K (m q.1)) :
    Submodule ℝ (C(K, ℝ) × H) where
  carrier := T
  zero_mem' := by
    apply (hT 0).2
    constructor
    · exact R.map_zero
    · change (0 : C(K, ℝ)) = L 0 + ContinuousMap.const K (m 0)
      ext p
      simp
  add_mem' := by
    intro q r hq hr
    obtain ⟨hqR, hqL⟩ := (hT q).1 hq
    obtain ⟨hrR, hrL⟩ := (hT r).1 hr
    apply (hT (q + r)).2
    constructor
    · change R (q.2 + r.2) = q.2 + r.2
      rw [map_add, hqR, hrR]
    · change q.1 + r.1 =
        L (q.2 + r.2) + ContinuousMap.const K (m (q.1 + r.1))
      rw [map_add, map_add]
      ext p
      have hqVal := congrArg (fun a : C(K, ℝ) => a p) hqL
      have hrVal := congrArg (fun a : C(K, ℝ) => a p) hrL
      change q.1 p = L q.2 p + m q.1 at hqVal
      change r.1 p = L r.2 p + m r.1 at hrVal
      change q.1 p + r.1 p = (L q.2 p + L r.2 p) + (m q.1 + m r.1)
      rw [hqVal, hrVal]
      abel
  smul_mem' := by
    intro c q hq
    obtain ⟨hqR, hqL⟩ := (hT q).1 hq
    apply (hT (c • q)).2
    constructor
    · change R (c • q.2) = c • q.2
      rw [map_smul, hqR]
    · change c • q.1 =
        L (c • q.2) + ContinuousMap.const K (m (c • q.1))
      rw [map_smul, map_smul]
      ext p
      have hqVal := congrArg (fun a : C(K, ℝ) => a p) hqL
      change q.1 p = L q.2 p + m q.1 at hqVal
      change c * q.1 p = c * L q.2 p + c * m q.1
      rw [hqVal, mul_add]

set_option synthInstance.maxHeartbeats 120000 in
/-- Assemble the value product and the two symmetric gradient terms as continuous maps. -/
private theorem graphProduct
    {K H : Type u} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (M : C(K, ℝ) × H →L[ℝ] H →L[ℝ] H) :
    ∃ P₀ : C(K, ℝ) × H →L[ℝ] C(K, ℝ) × H →L[ℝ] C(K, ℝ) × H,
      ∀ q r, P₀ q r = (q.1 * r.1, M q r.2 + M r q.2) := by
  let X := C(K, ℝ)
  let Y₀ := X × H
  let F : Y₀ →L[ℝ] X := ContinuousLinearMap.fst ℝ X H
  let G : Y₀ →L[ℝ] H := ContinuousLinearMap.snd ℝ X H
  let Pval : Y₀ →L[ℝ] Y₀ →L[ℝ] X :=
    ((ContinuousLinearMap.compL ℝ Y₀ X X).flip F).comp
      ((ContinuousLinearMap.mul ℝ X).comp F)
  let Pjet : Y₀ →L[ℝ] Y₀ →L[ℝ] H :=
    ((ContinuousLinearMap.compL ℝ Y₀ H H).flip G).comp M
  let valIn : X →L[ℝ] Y₀ := ContinuousLinearMap.inl ℝ X H
  let jetIn : H →L[ℝ] Y₀ := ContinuousLinearMap.inr ℝ X H
  let valPart : Y₀ →L[ℝ] Y₀ →L[ℝ] Y₀ :=
    (ContinuousLinearMap.compL ℝ Y₀ X Y₀ valIn).comp Pval
  let jetPart : Y₀ →L[ℝ] Y₀ →L[ℝ] Y₀ :=
    (ContinuousLinearMap.compL ℝ Y₀ H Y₀ jetIn).comp (Pjet + Pjet.flip)
  refine ⟨valPart + jetPart, ?_⟩
  intro q r
  change ((q.1 * r.1 + 0, 0 + (M q r.2 + M r q.2)) : Y₀) =
    (q.1 * r.1, M q r.2 + M r q.2)
  rw [add_zero, zero_add]

/-- The two components of the square identity give the pointwise and gradient identities. -/
private theorem componentSquareSums
    {K H : Type u} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (M : C(K, ℝ) × H →L[ℝ] H →L[ℝ] H)
    (a : Fin 4 → C(K, ℝ) × H)
    (hsq : (∑ j, ((a j).1 * (a j).1, M (a j) (a j).2 + M (a j) (a j).2)) =
      ((1, 0) : C(K, ℝ) × H)) :
    (∀ p : K, (∑ j, (a j).1 p ^ 2) = 1) ∧ (∑ j, M (a j) (a j).2) = 0 := by
  constructor
  · intro p
    let ev : C(K, ℝ) × H →L[ℝ] ℝ :=
      (ContinuousMap.evalCLM ℝ p).comp (ContinuousLinearMap.fst ℝ C(K, ℝ) H)
    have h := congrArg (fun q => ev q) hsq
    change ev (∑ j, ((a j).1 * (a j).1, M (a j) (a j).2 + M (a j) (a j).2)) = 1 at h
    rw [map_sum] at h
    change (∑ j, (a j).1 p * (a j).1 p) = 1 at h
    simpa only [pow_two] using h
  · let readJet : C(K, ℝ) × H →L[ℝ] H := ContinuousLinearMap.snd ℝ C(K, ℝ) H
    have h := congrArg (fun q => readJet q) hsq
    change readJet (∑ j, ((a j).1 * (a j).1, M (a j) (a j).2 + M (a j) (a j).2)) = 0 at h
    rw [map_sum] at h
    change (∑ j, (M (a j) (a j).2 + M (a j) (a j).2)) = 0 at h
    rw [Finset.sum_add_distrib] at h
    let z : H := ∑ j, M (a j) (a j).2
    change z + z = 0 at h
    change z = 0
    calc
      z = (1 / 2 : ℝ) • (z + z) := by
        rw [← two_smul ℝ z, smul_smul]
        norm_num
      _ = 0 := by rw [h, smul_zero]

/-- Pull the chart back along the continuous linear map applying the primitive in each slot. -/
private theorem pullbackChart
    {K H : Type u} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S₀ : Submodule ℝ (C(K, ℝ) × H))
    (P₀ : (C(K, ℝ) × H) →L[ℝ] (C(K, ℝ) × H) →L[ℝ] (C(K, ℝ) × H))
    (e₀ : C(K, ℝ) × H) (I₀ : H →L[ℝ] C(K, ℝ) × H)
    (hI : ∀ z, I₀ z ∈ S₀)
    (f : (Fin 3 → C(K, ℝ) × H) → Fin 4 → C(K, ℝ) × H)
    (hf₀ : f 0 = Fin.cases e₀ (fun _ => 0))
    (hf : ContDiffAt ℝ 1 f 0)
    (hdf : ∀ x, fderiv ℝ f 0 x = Fin.cases 0 x)
    (hunit : ∀ᶠ x in 𝓝 (0 : Fin 3 → C(K, ℝ) × H), (∀ i, x i ∈ S₀) →
      (∀ j, f x j ∈ S₀) ∧ (∑ j, P₀ (f x j) (f x j)) = e₀) :
    ∃ g : (Fin 3 → H) → Fin 4 → C(K, ℝ) × H,
      g 0 = Fin.cases e₀ (fun _ => 0) ∧ ContDiffAt ℝ 1 g 0 ∧
      (∀ x, fderiv ℝ g 0 x = Fin.cases 0 (fun i => I₀ (x i))) ∧
      ∀ᶠ x in 𝓝 (0 : Fin 3 → H), (∀ j, g x j ∈ S₀) ∧
        (∑ j, P₀ (g x j) (g x j)) = e₀ := by
  let J : (Fin 3 → H) →L[ℝ] (Fin 3 → C(K, ℝ) × H) :=
    ContinuousLinearMap.pi (fun i => I₀.comp (ContinuousLinearMap.proj i))
  have hJ : ∀ (x : Fin 3 → H) (i : Fin 3), J x i = I₀ (x i) := fun _ _ => rfl
  have hJ₀ : J 0 = 0 := J.map_zero
  have hfJ : ContDiffAt ℝ 1 f (J 0) := by rw [hJ₀]; exact hf
  refine ⟨f ∘ J, ?_, hfJ.comp 0 J.contDiff.contDiffAt, ?_, ?_⟩
  · change f (J 0) = _
    rw [hJ₀]
    exact hf₀
  · intro x
    have hDfJ : HasFDerivAt f (fderiv ℝ f 0) (J 0) := by
      rw [hJ₀]
      exact (hf.differentiableAt (by norm_num)).hasFDerivAt
    have hdg := (hDfJ.comp 0 J.hasFDerivAt).fderiv
    rw [hdg]
    change fderiv ℝ f 0 (J x) = Fin.cases 0 (fun i => I₀ (x i))
    rw [hdf]
    congr 1
  · have hJt : Tendsto J (𝓝 0) (𝓝 0) := by
      simpa only [hJ₀] using J.continuous.tendsto (0 : Fin 3 → H)
    filter_upwards [hJt.eventually hunit] with x hx
    have hJx : ∀ i, J x i ∈ S₀ := fun i => by rw [hJ]; exact hI (x i)
    exact hx hJx

theorem the_actual_graph_is_a_closed_algebra_and_each_unit_chart_lifts_with_zero_real_and_exact_imaginary_derivative :
  ∀ (K H : Type u) [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H],
    let X := C(K, ℝ)
    let Y₀ := X × H
    let e₀ : Y₀ := (1,0)
    ∀ (T : Set Y₀) (L : H →L[ℝ] X) (R : H →L[ℝ] H) (m : X →L[ℝ] ℝ)
      (I₀ : H →L[ℝ] Y₀) (M : Y₀ →L[ℝ] H →L[ℝ] H), IsClosed T →
      (∀ q : Y₀, q ∈ T ↔ R q.2 = q.2 ∧ q.1 = L q.2 + ContinuousMap.const K (m q.1)) →
      (∀ z, I₀ z = (L (R z), R z) ∧ I₀ z ∈ T ∧ m (I₀ z).1 = 0) →
      let mul := fun (q r : Y₀) => (q.1 * r.1, M q r.2 + M r q.2)
      e₀ ∈ T → (∀ q, mul e₀ q = q) → (∀ q r, mul q r = mul r q) →
      (∀ q ∈ T, ∀ r ∈ T, mul q r ∈ T) →
      (∀ q ∈ T, ∀ r ∈ T, ∀ s ∈ T, mul (mul q r) s = mul q (mul r s)) →
      ∃ (S₀ : Submodule ℝ Y₀) (P₀ : Y₀ →L[ℝ] Y₀ →L[ℝ] Y₀), (S₀ : Set Y₀) = T ∧
        (∀ q r, P₀ q r = mul q r) ∧ (∀ q, P₀ e₀ q = q) ∧
        (∀ q ∈ S₀, ∀ r ∈ S₀, P₀ q r ∈ S₀) ∧ (∀ q r, P₀ q r = P₀ r q) ∧
        (∀ q ∈ S₀, ∀ r ∈ S₀, ∀ s ∈ S₀, P₀ (P₀ q r) s = P₀ q (P₀ r s)) ∧
      ∀ f : (Fin 3 → Y₀) → Fin 4 → Y₀,
        f 0 = Fin.cases (motive := fun _ : Fin 4 => Y₀) e₀ (fun _ => 0) →
        ContDiffAt ℝ 1 f 0 →
        (∀ x, fderiv ℝ f 0 x = Fin.cases (motive := fun _ : Fin 4 => Y₀) 0 x) →
        (∀ᶠ x in 𝓝 (0 : Fin 3 → Y₀), (∀ i, x i ∈ S₀) →
          (∀ j, f x j ∈ S₀) ∧ (∑ j, P₀ (f x j) (f x j)) = e₀) →
      let a₀ := Fin.cases (motive := fun _ : Fin 4 => Y₀) e₀ (fun _ => 0)
      ∃ g : (Fin 3 → H) → Fin 4 → Y₀, g 0 = a₀ ∧ ContDiffAt ℝ 1 g 0 ∧
        (∀ x, fderiv ℝ g 0 x = Fin.cases (motive := fun _ : Fin 4 => Y₀) 0
          (fun i => (L (R (x i)), R (x i)))) ∧
        ∀ᶠ x in 𝓝 (0 : Fin 3 → H), (∀ j, g x j ∈ T) ∧
          (∀ p : K, (∑ j, (g x j).1 p ^ 2) = 1) ∧
          (∑ j, M (g x j) (g x j).2) = 0 := by
  intro K H _ _ _ _ _ X Y₀ e₀ T L R m I₀ M _hclosed hT hI mul _he hleft hcomm hmul hassoc
  let S₀ : Submodule ℝ Y₀ := graphSubmodule T L R m hT
  have hST : (S₀ : Set Y₀) = T := rfl
  have hmem : ∀ q : Y₀, q ∈ S₀ ↔ q ∈ T := fun _ => Iff.rfl
  obtain ⟨P₀, hP⟩ := graphProduct M
  change ∀ q r, P₀ q r = mul q r at hP
  refine ⟨S₀, P₀, hST, hP, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    rw [hP, hleft]
  · intro q hq r hr
    rw [hP]
    exact (hmem _).2 (hmul q ((hmem _).1 hq) r ((hmem _).1 hr))
  · intro q r
    simp only [hP, hcomm q r]
  · intro q hq r hr s hs
    simp only [hP]
    exact hassoc q ((hmem _).1 hq) r ((hmem _).1 hr) s ((hmem _).1 hs)
  · intro f hf₀ hf hdf hunit a₀
    have hI₀ : ∀ z, I₀ z ∈ S₀ := fun z => (hmem _).2 (hI z).2.1
    obtain ⟨g, hg₀, hg, hdg, hnear⟩ :=
      pullbackChart S₀ P₀ e₀ I₀ hI₀ f hf₀ hf hdf hunit
    refine ⟨g, hg₀, hg, ?_, ?_⟩
    · intro x
      rw [hdg]
      have hslots : (fun i : Fin 3 => I₀ (x i)) =
          fun i => (L (R (x i)), R (x i)) :=
        funext fun i => (hI (x i)).1
      rw [hslots]
    · filter_upwards [hnear] with x hx
      have hsq := hx.2
      simp only [hP] at hsq
      refine ⟨fun j => (hmem _).1 (hx.1 j), ?_⟩
      exact componentSquareSums M (g x) hsq

end KnotHolonomy.ProofExecution20261113.TheClosedSecondJetGraphHasItsTrueBilinearProductAndLiftedThreeParameterUnitaryIncrement
