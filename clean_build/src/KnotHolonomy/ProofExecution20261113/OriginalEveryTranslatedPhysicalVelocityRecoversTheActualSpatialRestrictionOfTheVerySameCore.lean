import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
import KnotHolonomy.ProofExecution20261113.OriginalActualSpatialCoulombSlicesHaveTheirSameAngularGap
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftConstructsTheSupportedNativeValue
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndPlateausLocalizeTheNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndWeightExists
import KnotHolonomy.ProofExecution20261113.OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDActualEndPlateausLocalizeTheNativeConnection
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (ConnectionCore coreConnection EndRestrictionOutput)
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
open private endSlice end_slice_smooth end_slice_derivative sliceParameter slice_parameter_smooth
  slice_spatial_derivative slice_off_axis endUnitary endUnitary_apply endMatrix endMatrix_action endMatrix_entry from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
open private coefficientMatrix from
  KnotHolonomy.ProofExecution20261113.OriginalActualSpatialCoulombSlicesHaveTheirSameAngularGap
open private boundary_inclusion_derivative_is_invertible from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
set_option maxHeartbeats 1230000000
set_option maxRecDepth 166000
set_option synthInstance.maxHeartbeats 6300000
set_option synthInstance.maxSize 9200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryTranslatedPhysicalVelocityRecoversTheActualSpatialRestrictionOfTheVerySameCore

universe u

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

/-- Read the two columns using the inverse of the actual framing at this point. -/
private theorem matrix_of_end_action {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (e : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := disk) e p ∉ Set.range (Completion.surfaceMap disk)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let q := ASDGeometry.endPoint G e p hp
    ∀ (M : Matrix2) (T : ASDAdjoint.Fiber E q),
      (∀ z : E.Fiber q,
        WithLp.toLp 2 (fun i => ∑ j : Fin 2,
          M i j * ASDReference.endCoefficient E e q z j) =
        ASDReference.endCoefficient E e q (ASDAdjoint.AdjointFiber.toEnd _ T z)) →
      M = ASDAdjoint.modelMatrix (originalActualAdjointEndCoefficientLinear E e q T) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro q M T hM
  let U := endUnitary E e p hp
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have hColumns (j : Fin 2) :
      (fun i => ∑ k : Fin 2, M i k * b j k) =
      (fun i => ∑ k : Fin 2, endMatrix E e p hp T i k * b j k) := by
    let z := U.symm (b j)
    have hz : ASDReference.endCoefficient E e q z = b j :=
      (endUnitary_apply E e p hp z).trans (U.apply_symm_apply (b j))
    have h := (hM z).trans (endMatrix_action E e p hp T z).symm
    funext i
    have hi := congrArg (fun t : SU2Model => t i) h
    change (∑ k : Fin 2, M i k * ASDReference.endCoefficient E e q z k) =
      (∑ k : Fin 2, endMatrix E e p hp T i k * ASDReference.endCoefficient E e q z k) at hi
    rw [hz] at hi
    exact hi
  have hEq : M = endMatrix E e p hp T := by
    ext i j
    simpa [b, EuclideanSpace.basisFun_apply, PiLp.single_apply, mul_ite] using
      congrFun (hColumns j) i
  have hRead := coefficientMatrix E e p hp T
  rw [AdjointModelIdentification.modelIdentification.property] at hRead
  rw [original_actual_adjoint_end_coefficient_linear_full_value]
  exact hEq.trans hRead.symm

/-- Fix the connection by uniqueness before reading its value on a spatial tangent. -/
private theorem actual_restriction_on_slice (S : ASDSetup.Raw.{u} disk ν omega)
    (hS : S.GeometryConditions) (a : ConnectionCore S)
    (R : EndRestrictionOutput S (coreConnection S a)) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    ∀ (e : Bool) (r : Completion.PositiveTime) (hr : 1 < r.val)
      (x : Complement (ASDGeometry.endKnot (K := K) e)) (w : TangentSpace (𝓡 3) x),
      let q := endSlice G e r x
      let v := mfderiv (𝓡 3) (𝓡 4) (endSlice G e r) x w
      (R.connection e r hr).val x w = (S.boundary e).val x w +
        ASDAdjoint.modelMatrix
          (originalActualAdjointEndCoefficientLinear E e q (a.val.val q ![v])) := by
  intro G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E e r hr x w q v
  obtain ⟨R₀, hAct⟩ :=
    OriginalASDPerturbedCoreHasItsActualEndRestrictions.the_original_perturbed_core_has_its_actual_end_restrictions
      S hS a
  have hConnection : R₀.connection e r hr = R.connection e r hr :=
    R.unique e r hr _ (R₀.equation e r hr)
  let X := Complement (ASDGeometry.endKnot (K := K) e)
  let p := sliceParameter e r x
  have hp : ASDGeometry.openEndMap (d := disk) e p ∉ Set.range (Completion.surfaceMap disk) :=
    slice_off_axis G e r x
  let u : TangentSpace Completion.ambientEndModel p :=
    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : X → UnitS3) x w, 0)
  have hSpace : ASDGeometry.endSpatialVector G e p hp u = w :=
    (boundary_inclusion_derivative_is_invertible x).inverse_apply_eq.mpr rfl
  have hLift : v = ASDGeometry.endVector G e p hp u := by
    have h := slice_spatial_derivative G e r p rfl hp u rfl
    dsimp only at h
    rw [hSpace] at h
    exact h
  let M := (R.connection e r hr).val x w - (S.boundary e).val x w
  have hMatrix : M = ASDAdjoint.modelMatrix
      (originalActualAdjointEndCoefficientLinear E e q (a.val.val q ![v])) := by
    apply matrix_of_end_action E e p hp M (a.val.val q ![v])
    intro z
    have h := hAct e r hr p rfl hp u rfl z
    dsimp only at h
    rw [hConnection, hSpace] at h
    rw [hLift]
    exact h
  rw [← hMatrix, add_comm]
  exact (sub_add_cancel _ _).symm

/-- The shift is specified only on the collar. At a slice contained in it, its
composition with the slice agrees everywhere on the boundary complement. -/
private theorem translated_slice_read {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (e : Bool) (δ : ℝ) (hδ : 0 ≤ δ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let X := Complement (ASDGeometry.endKnot (K := K) e)
    let Em := ASDGeometry.openEndMap (d := disk) e
    ∀ (f : OpenPartialHomeomorph P P) (A : ASDAdjoint.CovariantTensor E 1),
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
        ∀ hz : Em z ∉ Set.range (Completion.surfaceMap disk),
          (f (ASDGeometry.endPoint G e z hz)).val = Em (originalCylinderTimeShift δ hδ z)) →
      ∀ (r r' : Completion.PositiveTime), 1 < r.val → r'.val = r.val + δ →
      ∀ (x : X) (w : TangentSpace (𝓡 3) x),
        let q := endSlice G e r x
        let v := mfderiv (𝓡 3) (𝓡 4) (endSlice G e r) x w
        let q' := endSlice G e r' x
        let v' := mfderiv (𝓡 3) (𝓡 4) (endSlice G e r') x w
        q ∈ f.source →
        originalActualAdjointEndCoefficientLinear E e (f q)
          (A (f q) ![mfderiv (𝓡 4) (𝓡 4) f q v]) =
        originalActualAdjointEndCoefficientLinear E e q' (A q' ![v']) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P X Em f A hf hMove r r' hr ht x w q v q' v' hq
  have hComp : (f : P → P) ∘ endSlice G e r = endSlice G e r' := by
    funext y
    apply Subtype.ext
    have hp : originalCylinderTimeShift δ hδ (sliceParameter e r y) =
        sliceParameter e r' y := by
      apply Prod.ext
      · rfl
      · exact Subtype.ext ht.symm
    exact (hMove (sliceParameter e r y) hr (slice_off_axis G e r y)).trans
      (congrArg Em hp)
  have hfq : MDifferentiableAt (𝓡 4) (𝓡 4) f q :=
    (hf.contMDiffAt (f.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have hSlice := (end_slice_smooth G e r x).mdifferentiableAt (by simp)
  have hd := mfderiv_comp x (f := endSlice G e r) (g := (f : P → P)) hfq hSlice
  have hv : mfderiv (𝓡 3) (𝓡 4) ((f : P → P) ∘ endSlice G e r) x w =
      mfderiv (𝓡 4) (𝓡 4) f q v := DFunLike.congr_fun hd w
  let readAt := fun g : X → P =>
    originalActualAdjointEndCoefficientLinear E e (g x)
      (A (g x) ![mfderiv (𝓡 3) (𝓡 4) g x w])
  rw [← hv]
  exact congrArg readAt hComp

/-- Remove the scalar in the same model in which the coefficient was measured. -/
private theorem unscale_one_slot {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) (e : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    ∀ (f : P → P) (A B : ASDAdjoint.CovariantTensor E 1) (c : ℝ), 0 < c →
      ∀ (q : P) (v : TangentSpace (𝓡 4) q),
        (originalActualAdjointEndCoefficientLinear E e q).IsInvertible →
        B q = c • originalActualAdjointTensorPullback E J e f A q →
        c⁻¹ • ASDAdjoint.modelMatrix
          (originalActualAdjointEndCoefficientLinear E e q (B q ![v])) =
        ASDAdjoint.modelMatrix (originalActualAdjointEndCoefficientLinear E e (f q)
          (A (f q) ![mfderiv (𝓡 4) (𝓡 4) f q v])) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P f A B c hc q v hInv hB
  let C := fun p : P => originalActualAdjointEndCoefficientLinear E e p
  let T := originalActualAdjointTensorPullback E J e f A
  let L := mfderiv (𝓡 4) (𝓡 4) f q
  have hv : ∀ i : Fin 1, (![L v] : Fin 1 → TangentSpace (𝓡 4) (f q)) i =
      L ((![v] : Fin 1 → TangentSpace (𝓡 4) q) i) := by
    intro i
    rw [Subsingleton.elim i (0 : Fin 1)]
    rfl
  have hPull : C q (T q ![v]) = C (f q) (A (f q) ![L v]) := by
    have h := original_actual_tensor_pullback_coefficient_at_vectors
      E J e f T A q hInv rfl ![v] ![L v] hv
    simpa only [C, original_actual_adjoint_end_coefficient_linear_full_value] using h.symm
  have hScaled : C q (B q ![v]) = c • C (f q) (A (f q) ![L v]) := by
    rw [hB, _root_.smul_apply, map_smul]
    exact congrArg (fun t : ASDAdjoint.AdjointModel => c • t) hPull
  let M := SU2HilbertTrace.toMatrix
  let Iden := AdjointModelIdentification.modelIdentification.val
  have hScale (t : ASDAdjoint.AdjointModel) :
      ASDAdjoint.modelMatrix (c • t) = c • ASDAdjoint.modelMatrix t := by
    rw [← AdjointModelIdentification.modelIdentification_full_value,
      ← AdjointModelIdentification.modelIdentification_full_value]
    change M (Iden (c • t)) = c • M (Iden t)
    rw [map_smul, map_smul]
  change c⁻¹ • ASDAdjoint.modelMatrix (C q (B q ![v])) = _
  rw [hScaled, hScale, inv_smul_smul₀ hc.ne']

theorem the_same_end_restriction_reads_the_reference_plus_the_inverse_scaled_actual_translated_tangent :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let H := ASDAdjoint.CovariantTensor E 1
    let h := fun p : P => actualCompletedHeight disk p.val
    S.GeometryConditions → ∀ e : Bool,
      let Z := Complement (ASDGeometry.endKnot (K := K) e)
      let Em := ASDGeometry.openEndMap (d := disk) e
      let U := {p : P | p.val ∈ Set.range Em ∧ 1 < h p}
      let mid := {p : P | p ∈ U ∧ 5/2 < h p ∧ h p < 129/32}
      ∀ (a : ConnectionCore S) (R : EndRestrictionOutput S (coreConnection S a))
        (δ : ℝ) (hδ : 0 ≤ δ) (f : OpenPartialHomeomorph P P)
        (c : ℝ) (B : H), 0 < c →
        f.source = U → ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
        (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
          ∀ hz : Em z ∉ Set.range (Completion.surfaceMap disk),
            (f (ASDGeometry.endPoint G e z hz)).val = Em (originalCylinderTimeShift δ hδ z)) →
        (∀ q ∈ mid, B q = c • originalActualAdjointTensorPullback E J e f a.val.val q) →
        ∀ (r r' : Completion.PositiveTime), 5/2 < r.val → r.val < 129/32 →
          r'.val = r.val + δ → ∀ (hr' : 1 < r'.val) (x : Z) (w : TangentSpace (𝓡 3) x),
          let q := endSlice G e r x
          let v := mfderiv (𝓡 3) (𝓡 4) (endSlice G e r) x w
          (R.connection e r' hr').val x w = (S.boundary e).val x w +
            c⁻¹ • ASDAdjoint.modelMatrix (originalActualAdjointEndCoefficientLinear E e q (B q ![v])) := by
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P
  let _ : MeasurableSpace P := borel _
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro H h hS e Z Em U mid a R δ hδ f c B hc hSource hf hMove hB r r' hlo hhi ht hr' x w q v
  have hr : 1 < r.val := by linarith only [hlo]
  have hHeight : h q = r.val :=
    actualCompletedHeight_openEnd disk e (sliceParameter e r x)
  have hU : q ∈ U := by
    refine ⟨⟨sliceParameter e r x, rfl⟩, ?_⟩
    exact hr.trans_eq hHeight.symm
  have hMid : q ∈ mid :=
    ⟨hU, hlo.trans_eq hHeight.symm, hHeight.trans_lt hhi⟩
  have hq : q ∈ f.source := hSource.symm ▸ hU
  have hInv : (originalActualAdjointEndCoefficientLinear E e q).IsInvertible :=
    original_actual_adjoint_end_coefficient_linear_isInvertible
      E e (sliceParameter e r x) (slice_off_axis G e r x)
  have hScale := unscale_one_slot E J e f a.val.val B c hc q v hInv (hB q hMid)
  have hRead := translated_slice_read E e δ hδ f a.val.val hf hMove r r' hr ht x w hq
  rw [hScale, hRead]
  exact actual_restriction_on_slice S hS a R e r' hr' x w

end KnotHolonomy.ProofExecution20261113.OriginalEveryTranslatedPhysicalVelocityRecoversTheActualSpatialRestrictionOfTheVerySameCore
