import Pro002V004.OriginalSignedEndCoefficientAlgebra
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationFiniteJetBound
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Pro002Resume.OriginalEndSmoothExtendedSlice
import Pro002V004.OriginalEndPhysicalForward
import Pro002V004.OriginalBoundaryCompactStripCoefficients
import Pro002V004.OriginalFixedStripNativeFirstRowsAssembly

/- Actual fixed-strip proof units, with unchanged original public statements. -/

/- Original namespace unit: OriginalEndJetCoefficientMaps -/
noncomputable section
open Set Function
open scoped BigOperators Matrix
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationFiniteJetBound
open Pro002V004.OriginalSignedEndCoefficientAlgebra
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 800000

namespace Pro002V004.OriginalEndJetCoefficientMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev FirstArray := PiLp 2 (fun _ : Fin 2 → Fin 4 => E)
abbrev ValueArray := PiLp 2 (fun _ : Fin 4 => E)

/-- Exact original signed boundary Hessian contraction of the first tensor. -/
def hessianRead (sigma : ℝ) (J : FirstArray (E := E)) : ValueArray (E := E) :=
  WithLp.toLp 2 (Fin.cases (∑ j : Fin 3, J ![j.succ,j.succ])
    (fun i : Fin 3 => -(sigma • J ![i.succ,0]) +
      (J ![(SphereIntegration.coneHodgeFirst i).succ,(SphereIntegration.coneHodgeSecond i).succ] -
        J ![(SphereIntegration.coneHodgeSecond i).succ,(SphereIntegration.coneHodgeFirst i).succ])))

def hessianLinear (sigma : ℝ) : FirstArray (E := E) →ₗ[ℝ] ValueArray (E := E) where
  toFun := hessianRead sigma
  map_add' u v := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (∑ j : Fin 3, (u ![j.succ,j.succ] + v ![j.succ,j.succ])) = _
      exact Finset.sum_add_distrib
    · change -(sigma • (u ![j.succ,0] + v ![j.succ,0])) +
        ((u ![(SphereIntegration.coneHodgeFirst j).succ,(SphereIntegration.coneHodgeSecond j).succ] +
          v ![(SphereIntegration.coneHodgeFirst j).succ,(SphereIntegration.coneHodgeSecond j).succ]) -
        (u ![(SphereIntegration.coneHodgeSecond j).succ,(SphereIntegration.coneHodgeFirst j).succ] +
          v ![(SphereIntegration.coneHodgeSecond j).succ,(SphereIntegration.coneHodgeFirst j).succ])) =
        (-(sigma • u ![j.succ,0]) +
          (u ![(SphereIntegration.coneHodgeFirst j).succ,(SphereIntegration.coneHodgeSecond j).succ] -
            u ![(SphereIntegration.coneHodgeSecond j).succ,(SphereIntegration.coneHodgeFirst j).succ])) +
        (-(sigma • v ![j.succ,0]) +
          (v ![(SphereIntegration.coneHodgeFirst j).succ,(SphereIntegration.coneHodgeSecond j).succ] -
            v ![(SphereIntegration.coneHodgeSecond j).succ,(SphereIntegration.coneHodgeFirst j).succ]))
      simp only [smul_add,neg_add_rev]
      abel
  map_smul' a u := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (∑ j : Fin 3, a • u ![j.succ,j.succ]) = a • (∑ j : Fin 3, u ![j.succ,j.succ])
      exact Finset.smul_sum.symm
    · change -(sigma • (a • u ![j.succ,0])) +
        ((a • u ![(SphereIntegration.coneHodgeFirst j).succ,(SphereIntegration.coneHodgeSecond j).succ]) -
        (a • u ![(SphereIntegration.coneHodgeSecond j).succ,(SphereIntegration.coneHodgeFirst j).succ])) =
        a • (-(sigma • u ![j.succ,0]) +
          (u ![(SphereIntegration.coneHodgeFirst j).succ,(SphereIntegration.coneHodgeSecond j).succ] -
          u ![(SphereIntegration.coneHodgeSecond j).succ,(SphereIntegration.coneHodgeFirst j).succ]))
      rw [smul_add,smul_neg,smul_sub,smul_comm sigma a]

theorem hessianRead_norm_le (sigma : ℝ) (hSign : sigma = 1 ∨ sigma = -1)
    (J : FirstArray (E := E)) : ‖hessianRead sigma J‖ ≤ 12 * ‖J‖ := by
  have hN (i j : Fin 4) : ‖J ![i,j]‖ ≤ ‖J‖ := PiLp.norm_apply_le J ![i,j]
  have hSig : ‖sigma‖ = 1 := by rcases hSign with rfl | rfl <;> norm_num
  have hSlot (i : Fin 4) : ‖hessianRead sigma J i‖ ≤ 3 * ‖J‖ := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change ‖∑ j : Fin 3, J ![j.succ,j.succ]‖ ≤ _
      calc
        _ ≤ ∑ j : Fin 3, ‖J ![j.succ,j.succ]‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin 3, ‖J‖ := Finset.sum_le_sum fun j _ => hN _ _
        _ = _ := by simp
    · change ‖-(sigma • J ![j.succ,0]) +
        (J ![(SphereIntegration.coneHodgeFirst j).succ,(SphereIntegration.coneHodgeSecond j).succ] -
          J ![(SphereIntegration.coneHodgeSecond j).succ,(SphereIntegration.coneHodgeFirst j).succ])‖ ≤ _
      have h0 := hN j.succ 0
      have h1 := hN (SphereIntegration.coneHodgeFirst j).succ (SphereIntegration.coneHodgeSecond j).succ
      have h2 := hN (SphereIntegration.coneHodgeSecond j).succ (SphereIntegration.coneHodgeFirst j).succ
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg,norm_smul,hSig,one_mul]
      have hs := norm_sub_le
        (J ![(SphereIntegration.coneHodgeFirst j).succ,(SphereIntegration.coneHodgeSecond j).succ])
        (J ![(SphereIntegration.coneHodgeSecond j).succ,(SphereIntegration.coneHodgeFirst j).succ])
      linarith
  calc
    _ ≤ ∑ i : Fin 4, ‖hessianRead sigma J i‖ := same_finite_native_tuple_norm_le_sum _
    _ ≤ ∑ _i : Fin 4, 3 * ‖J‖ := Finset.sum_le_sum fun i _ => hSlot i
    _ = _ := by simp; ring

def hessianMap (sigma : ℝ) (hSign : sigma = 1 ∨ sigma = -1) :
    FirstArray (E := E) →L[ℝ] ValueArray (E := E) :=
  (hessianLinear (E := E) sigma).mkContinuous 12 (hessianRead_norm_le (E := E) sigma hSign)

/-- The same temporal first-row extraction, retaining the actual signed
source scalar convention. -/
def timeLinear (sigma : ℝ) : FirstArray (E := E) →ₗ[ℝ] ValueArray (E := E) :=
  (temporalSignedLinear (E := E) sigma).comp
    ({ toFun := fun J => WithLp.toLp 2 (fun i => J ![0,i])
       map_add' := by
         intro u v
         apply PiLp.ext
         intro i
         rfl
       map_smul' := by
         intro c u
         apply PiLp.ext
         intro i
         rfl } : FirstArray (E := E) →ₗ[ℝ] ValueArray (E := E))

theorem timeLinear_norm_le (sigma : ℝ) (hSign : sigma = 1 ∨ sigma = -1)
    (J : FirstArray (E := E)) : ‖timeLinear sigma J‖ ≤ 4 * ‖J‖ := by
  change ‖temporalSignedRead sigma (WithLp.toLp 2 (fun i => J ![0,i]))‖ ≤ _
  rw [temporalSignedRead_norm sigma hSign]
  calc
    _ ≤ ∑ i : Fin 4, ‖J ![0,i]‖ := same_finite_native_tuple_norm_le_sum _
    _ ≤ ∑ _i : Fin 4, ‖J‖ := Finset.sum_le_sum fun i _ => PiLp.norm_apply_le J ![0,i]
    _ = _ := by simp

def timeMap (sigma : ℝ) (hSign : sigma = 1 ∨ sigma = -1) :
    FirstArray (E := E) →L[ℝ] ValueArray (E := E) :=
  (timeLinear (E := E) sigma).mkContinuous 4 (timeLinear_norm_le (E := E) sigma hSign)

/-- A continuous literal triple whose values on the same dense source core
satisfy the original closed-cylinder graph extends into that very carrier.
No new cylinder or source subspace is chosen. -/
theorem same_dense_literal_triples_enter_the_given_closed_cylinder
    {X L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    (Cyl : ClosedSubmodule ℝ (L × L × L))
    (value time spatial : X →L[ℝ] L)
    (D : Set X) (hD : Dense D)
    (hCore : ∀ x ∈ D, (value x,time x,spatial x) ∈ Cyl.toSubmodule) :
    ∃ R : X →L[ℝ] Cyl, ∀ x, (R x : L × L × L) = (value x,time x,spatial x) := by
  let raw : X →L[ℝ] (L × L × L) := value.prod (time.prod spatial)
  have hClosed : IsClosed {x : X | raw x ∈ Cyl.toSubmodule} :=
    Cyl.isClosed.preimage raw.continuous
  have hMem : ∀ x, raw x ∈ Cyl.toSubmodule := by
    have hClosure := closure_minimal (show D ⊆ {x : X | raw x ∈ Cyl.toSubmodule} from hCore)
      hClosed
    rw [hD.closure_eq] at hClosure
    exact fun x => hClosure (Set.mem_univ x)
  exact ⟨raw.codRestrict Cyl.toSubmodule hMem,fun _ => rfl⟩

end Pro002V004.OriginalEndJetCoefficientMaps

end -- noncomputable section for OriginalEndJetCoefficientMaps


/- Original namespace unit: OriginalSignedEndSlices -/
noncomputable section
open Set Function Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Pro002V004.OriginalSignedEndCoefficientAlgebra
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace Pro002V004.OriginalSignedEndSlices

/-- The original scalar plus one-form slice with the temporal coefficient
signed in the same boundary bundle. The spatial one-form is unchanged. -/
def signedBoundarySlice {K : Representative} (σ : ℝ) (f : FixedCone.SmoothExtended K) :
    FixedCone.SmoothExtended K := (σ • f.1,f.2)

theorem original_boundary_slice_has_its_literal_signed_coordinates
    {K : Representative} (nu : ℝ) (z₀ : Circle)
    (σ : ℝ) (f : FixedCone.SmoothExtended K)
    (b : KnotHolonomy.Family.KnotComplement.Complement K) :
    FixedCone.fieldCoordinates K nu z₀
      (FixedCone.smoothNativeField K (signedBoundarySlice σ f)) b =
      temporalSignedRead σ
        (FixedCone.fieldCoordinates K nu z₀ (FixedCone.smoothNativeField K f) b) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

/-- Constant temporal signing commutes with the original boundary covariant
derivative. This uses the original connection's actual Leibniz law. -/
theorem original_signed_temporal_slice_has_its_same_boundary_covariant_derivative
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw disk ν omega) (side : Bool) :
    let Kb := ASDGeometry.endKnot (K := K) side
    let D := GaugeGeometry.hilbertNativeAdjointConnection (𝓡 3)
      (S.boundary side).val (S.boundary side).property.1
    ∀ (σ : ℝ) (f : FixedCone.SmoothExtended Kb)
      (b : KnotHolonomy.Family.KnotComplement.Complement Kb)
      (v : TangentSpace (𝓡 3) b),
      D (signedBoundarySlice σ f).1 b v = σ • D f.1 b v := by
  intro Kb D σ f b v
  have h := D.isCovariantDerivativeOnUniv.smul_const σ
    ((f.1.contMDiff b).mdifferentiableAt (by simp))
  exact congrArg (fun L => L v) h

end Pro002V004.OriginalSignedEndSlices

end -- noncomputable section for OriginalSignedEndSlices


/- Original namespace unit: OriginalEndLiteralHessianRow -/
noncomputable section
open Set Function Bundle Manifold Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open Pro002Resume.OriginalEndSpatialDivergenceRow Pro002Resume.OriginalEndRaisedTrace
open Pro002V004.OriginalEndSpatialCurlRow Pro002V004.OriginalEndTemporalComponentSpatialRow
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002NativeEndFirstJetColorNorm
open OriginalASDRegularSourcePRO002RealizationFiniteJetBound
open OriginalASDRegularSourcePRO002HigherNativeVanishingJets
open scoped Topology Manifold ContDiff BigOperators Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open private bframe raisedEntries from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarLaplacianHasItsActualProductSplit

namespace Pro002V004.OriginalEndLiteralHessianRow
universe u

/-- Both literal boundary Hessian components are contractions of the same
original first covariant tensor. This exposes the actual divergence,
negative scalar differential and oriented cone curl before taking norms. -/
theorem original_smooth_end_hessian_has_its_literal_native_first_jet_rows
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hν : 0 < (ν : ℝ)) :
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
    ∀ (side : Bool) (z₀ : Circle) (tm : ↥Completion.PositiveTime),
      1 < tm.val →
      let Kb := ASDGeometry.endKnot (K := K) side
      let B := KnotHolonomy.Family.KnotComplement.Complement Kb
      let q := actualEndSlice S.completion side tm
      ∀ (f : FixedCone.SmoothExtended Kb),
        (∀ b, f.1 b = AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficient S.bundle side (q b)
            (a (q b) (fun _ => ASDGeometry.endVector S.completion side (b.val,tm)
              (actual_boundary_cylinder_is_off_surface S.completion side (b,tm)) (0,1))))) →
        (∀ b v, f.2 b v = AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficient S.bundle side (q b)
            (a (q b) (fun _ => ASDGeometry.endVector S.completion side (b.val,tm)
              (actual_boundary_cylinder_is_off_surface S.completion side (b,tm)) (v,0))))) →
        ∀ y : B,
          let H := SphereIntegration.nativeConeExtendedHessian Kb hν.ne' z₀
            (S.boundary side).val (S.boundary side).property.1
              (S.boundary side).property.2
          let pe := (y.val,tm)
          let hp := actual_boundary_cylinder_is_off_surface S.completion side (y,tm)
          let frame := actualEndMetricFrame S side pe hp z₀
          let color := fun z : ASDAdjoint.Fiber S.bundle (q y) =>
            AdjointModelIdentification.modelIdentification.val
              (originalActualAdjointEndCoefficientLinear S.bundle side (q y) z)
          let J := CovariantSobolev.jetAt ASDAdjoint.AdjointModel
            S.metricData.metric S.nativeAdjoint.val a 1 (q y)
          (H f).1 y = ∑ l : Fin 3, color (J ![frame l.succ,frame l.succ]) ∧
          ∀ i : Fin 3,
            (H f).2 y (SphereIntegration.patchedConeFrame Kb (ν : ℝ) z₀ y i) =
              -color (J ![frame i.succ,frame 0]) +
                (color (J ![frame (SphereIntegration.coneHodgeFirst i).succ,
                    frame (SphereIntegration.coneHodgeSecond i).succ]) -
                  color (J ![frame (SphereIntegration.coneHodgeSecond i).succ,
                    frame (SphereIntegration.coneHodgeFirst i).succ])) := by
  classical
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro _P a ha side z₀ tm ht Kb B q f hφ hα y H pe hp0 outFrame color outJet
  let JT := AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
    S.metricData.metric S.reference.val.val S.nativeAdjoint a ha 1
  let J := JT (q y)
  have hJ (w) : J w = CovariantSobolev.jetAt ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val a 1 (q y) w :=
    congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint a ha 1 (q y)) w
  let p := (y.val,tm)
  let hp := actual_boundary_cylinder_is_off_surface S.completion side (y,tm)
  let frame := actualEndMetricFrame S side p hp z₀
  let R := fun z : ASDAdjoint.Fiber S.bundle (q y) =>
    AdjointModelIdentification.modelIdentification.val
      (originalActualAdjointEndCoefficientLinear S.bundle side (q y) z)
  let e := SphereIntegration.patchedConeFrame Kb (ν : ℝ) z₀ y
  let V := fun v : TangentSpace (𝓡 3) y =>
    ASDGeometry.endVector S.completion side p hp (v,0)
  let D := GaugeGeometry.hilbertNativeAdjointConnection (𝓡 3)
    (S.boundary side).val (S.boundary side).property.1
  let hD := GaugeGeometry.hilbertNativeAdjointConnection_contMDiff (𝓡 3)
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
  have hFrame (i : Fin 3) : frame i.succ = V (e i) := rfl
  have hZero : frame 0 = ASDGeometry.endVector S.completion side p hp (0,1) := rfl
  let L : TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 4) (q y) :=
    mfderiv (𝓡 3) (𝓡 4) (actualEndSlice S.completion side tm) y
  have hL (v : TangentSpace (𝓡 3) y) : L v = V v :=
    actualEndSlice_derivative_is_original_endVector S.completion side tm y v
  let Rlin : ASDAdjoint.Fiber S.bundle (q y) →L[ℝ] SU2HilbertTrace.HilbertSU2 :=
    (AdjointModelIdentification.modelIdentification.val.toContinuousLinearEquiv.toContinuousLinearMap).comp
        (originalActualAdjointEndCoefficientLinear S.bundle side (q y))
  let C : ContinuousMultilinearMap ℝ
      (fun _ : Fin 2 => TangentSpace (𝓡 3) y) SU2HilbertTrace.HilbertSU2 :=
    Rlin.compContinuousMultilinearMap
      (J.compContinuousLinearMap (fun _ : Fin 2 => L))
  have hC (u v : TangentSpace (𝓡 3) y) : C ![u,v] = R (J ![V u,V v]) := by
    change R (J (fun i : Fin 2 => L (![u,v] i))) = _
    have hArgs : (fun i : Fin 2 => L (![u,v] i)) = ![V u,V v] := by
      funext i
      fin_cases i
      · exact hL u
      · exact hL v
    rw [hArgs]
  have hDiv : SphereIntegration.coneSmoothCoordinateDivergence Kb hν.ne' z₀ D hD f.2 y =
      ∑ l : Fin 3, R (J ![frame l.succ,frame l.succ]) := by
    rw [original_spatial_divergence_is_the_same_first_jet_contraction
      S hGeom hν.ne' a ha side z₀ tm ht f.2 hα y]
    calc
      _ = ∑ i : Fin 3, ∑ j : Fin 3, raisedEntries Kb (ν : ℝ) z₀ y i j •
          C ![bframe Kb z₀ y i,bframe Kb z₀ y j] := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hC,hJ]
      _ = ∑ l : Fin 3, C ![e l,e l] :=
        original_raised_coordinate_contraction_is_the_same_cone_frame_trace
          Kb hν.ne' z₀ y C.toMultilinearMap
      _ = _ := by simp only [hC,hFrame]
  have hDφ (i : Fin 3) : D f.1 y (e i) = R (J ![frame i.succ,frame 0]) := by
    have h := original_temporal_component_spatial_derivative_is_the_same_first_jet
      S hGeom a ha side z₀ tm ht f.1 hφ y (e i)
    simpa only [hFrame,hZero,hJ] using h
  have hCurl := (original_native_spatial_D1_and_hodge_are_the_same_first_jet_rows
    S hGeom hν.ne' a ha side z₀ tm ht f.2 hα y).2
  have hCurlRead (i : Fin 3) :
      SphereIntegration.nativeSmoothHodgeD1 Kb hν.ne' z₀ D hD f.2 y (e i) =
        R (J ![V (e (SphereIntegration.coneHodgeFirst i)),V (e (SphereIntegration.coneHodgeSecond i))]) -
        R (J ![V (e (SphereIntegration.coneHodgeSecond i)),V (e (SphereIntegration.coneHodgeFirst i))]) := by
    rw [hJ,hJ]
    exact hCurl i
  constructor
  · change SphereIntegration.coneSmoothCoordinateDivergence Kb hν.ne' z₀ D hD f.2 y =
      ∑ l : Fin 3, R (CovariantSobolev.jetAt ASDAdjoint.AdjointModel
        S.metricData.metric S.nativeAdjoint.val a 1 (q y) ![frame l.succ,frame l.succ])
    simpa only [hJ] using hDiv
  · intro i
    change -D f.1 y (e i) +
      SphereIntegration.nativeSmoothHodgeD1 Kb hν.ne' z₀ D hD f.2 y (e i) = _
    rw [hDφ,hCurlRead]
    simp only [hFrame,hJ]
    rfl

end Pro002V004.OriginalEndLiteralHessianRow

end -- noncomputable section for OriginalEndLiteralHessianRow


/- Original namespace unit: OriginalSignedEndLiteralHessianRow -/
noncomputable section
open Set Function Bundle Manifold Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open Pro002Resume.OriginalEndSpatialDivergenceRow Pro002Resume.OriginalEndRaisedTrace
open Pro002V004.OriginalEndSpatialCurlRow Pro002V004.OriginalEndTemporalComponentSpatialRow
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002NativeEndFirstJetColorNorm
open OriginalASDRegularSourcePRO002RealizationFiniteJetBound
open OriginalASDRegularSourcePRO002HigherNativeVanishingJets
open scoped Topology Manifold ContDiff BigOperators Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open private bframe raisedEntries from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarLaplacianHasItsActualProductSplit

namespace Pro002V004.OriginalSignedEndLiteralHessianRow
universe u

/-- Temporal signing changes only the literal scalar differential in the
same original boundary Hessian; the divergence and cone curl retain their
actual original rows. This statement is valid for every real multiplier. -/
theorem original_signed_end_hessian_has_its_literal_native_first_jet_rows
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hν : 0 < (ν : ℝ)) (σ : ℝ) :
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
    ∀ (side : Bool) (z₀ : Circle) (tm : ↥Completion.PositiveTime),
      1 < tm.val →
      let Kb := ASDGeometry.endKnot (K := K) side
      let B := KnotHolonomy.Family.KnotComplement.Complement Kb
      let q := actualEndSlice S.completion side tm
      ∀ (f : FixedCone.SmoothExtended Kb),
        (∀ b, f.1 b = AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficient S.bundle side (q b)
            (a (q b) (fun _ => ASDGeometry.endVector S.completion side (b.val,tm)
              (actual_boundary_cylinder_is_off_surface S.completion side (b,tm)) (0,1))))) →
        (∀ b v, f.2 b v = AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficient S.bundle side (q b)
            (a (q b) (fun _ => ASDGeometry.endVector S.completion side (b.val,tm)
              (actual_boundary_cylinder_is_off_surface S.completion side (b,tm)) (v,0))))) →
        ∀ y : B,
          let H := SphereIntegration.nativeConeExtendedHessian Kb hν.ne' z₀
            (S.boundary side).val (S.boundary side).property.1
              (S.boundary side).property.2
          let pe := (y.val,tm)
          let hp := actual_boundary_cylinder_is_off_surface S.completion side (y,tm)
          let frame := actualEndMetricFrame S side pe hp z₀
          let color := fun z : ASDAdjoint.Fiber S.bundle (q y) =>
            AdjointModelIdentification.modelIdentification.val
              (originalActualAdjointEndCoefficientLinear S.bundle side (q y) z)
          let J := CovariantSobolev.jetAt ASDAdjoint.AdjointModel
            S.metricData.metric S.nativeAdjoint.val a 1 (q y)
          (H (Pro002V004.OriginalSignedEndSlices.signedBoundarySlice σ f)).1 y = ∑ l : Fin 3, color (J ![frame l.succ,frame l.succ]) ∧
          ∀ i : Fin 3,
            (H (Pro002V004.OriginalSignedEndSlices.signedBoundarySlice σ f)).2 y (SphereIntegration.patchedConeFrame Kb (ν : ℝ) z₀ y i) =
              -(σ • color (J ![frame i.succ,frame 0])) +
                (color (J ![frame (SphereIntegration.coneHodgeFirst i).succ,
                    frame (SphereIntegration.coneHodgeSecond i).succ]) -
                  color (J ![frame (SphereIntegration.coneHodgeSecond i).succ,
                    frame (SphereIntegration.coneHodgeFirst i).succ])) := by
  classical
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro _P a ha side z₀ tm ht Kb B q f hφ hα y H pe hp frame color J
  have hUnsigned :=
    Pro002V004.OriginalEndLiteralHessianRow.original_smooth_end_hessian_has_its_literal_native_first_jet_rows
      S hGeom hν a ha side z₀ tm ht f hφ hα y
  let D := GaugeGeometry.hilbertNativeAdjointConnection (𝓡 3)
    (S.boundary side).val (S.boundary side).property.1
  let hD := GaugeGeometry.hilbertNativeAdjointConnection_contMDiff (𝓡 3)
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
  let e := SphereIntegration.patchedConeFrame Kb (ν : ℝ) z₀ y
  constructor
  · exact hUnsigned.1
  · intro i
    have hDφ : D f.1 y (e i) = color (J ![frame i.succ,frame 0]) := by
      exact original_temporal_component_spatial_derivative_is_the_same_first_jet
        S hGeom a ha side z₀ tm ht f.1 hφ y (e i)
    have hCurl : SphereIntegration.nativeSmoothHodgeD1 Kb hν.ne' z₀ D hD f.2 y (e i) =
        color (J ![frame (SphereIntegration.coneHodgeFirst i).succ,
          frame (SphereIntegration.coneHodgeSecond i).succ]) -
        color (J ![frame (SphereIntegration.coneHodgeSecond i).succ,
          frame (SphereIntegration.coneHodgeFirst i).succ]) := by
      have h := hUnsigned.2 i
      change -D f.1 y (e i) +
        SphereIntegration.nativeSmoothHodgeD1 Kb hν.ne' z₀ D hD f.2 y (e i) = _ at h
      rw [hDφ] at h
      exact add_left_cancel h
    change -D (Pro002V004.OriginalSignedEndSlices.signedBoundarySlice σ f).1 y (e i) +
      SphereIntegration.nativeSmoothHodgeD1 Kb hν.ne' z₀ D hD f.2 y (e i) = _
    rw [Pro002V004.OriginalSignedEndSlices.original_signed_temporal_slice_has_its_same_boundary_covariant_derivative
      S side σ f y (e i),hDφ,hCurl]

end Pro002V004.OriginalSignedEndLiteralHessianRow

end -- noncomputable section for OriginalSignedEndLiteralHessianRow


/- Original namespace unit: OriginalFixedStripNativeHessianRow -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators Matrix
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002Resume.OriginalEndSmoothExtendedSlice
open Pro002V004.OriginalSignedEndCoefficientAlgebra
open Pro002V004.OriginalSignedEndSlices
open Pro002V004.OriginalSignedEndLiteralHessianRow
open Pro002V004.OriginalEndJetCoefficientMaps
open Pro002V004.OriginalBoundaryCompactStripCoefficients
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalFixedStripNativeHessianRow
universe u

/-- The literal lift of the unchanged boundary vector has exactly its
original boundary Hessian, multiplied by the same fixed cutoff. This uses
the actual slice and the native first jet before taking any norm. -/
theorem a_literal_fixed_strip_lift_has_the_same_original_boundary_hessian
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hNu : 0 < (nu : ℝ)) (sigma : ℝ) (hSign : sigma = 1 ∨ sigma = -1) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    ∀ (side : Bool) (anchor : Circle),
      let Kb := ASDGeometry.endKnot (K := K) side
      let B := KnotHolonomy.Family.KnotComplement.Complement Kb
    ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
    ∀ (u : FixedCone.SmoothExtended Kb) (eta : ℝ → ℝ),
      (∀ (p : B × ↥Completion.PositiveTime), 1 < p.2.val →
        actualEndRankOneCoefficients S.bundle side (nu : ℝ) anchor a p =
          eta p.2.val • temporalSignedRead sigma
            (FixedCone.fieldCoordinates Kb (nu : ℝ) anchor
              (FixedCone.smoothNativeField Kb u) p.1)) →
    ∀ (y : B) (tm : ↥Completion.PositiveTime), 1 < tm.val →
      let q := actualEndMap S.completion side (y,tm)
      let hp := actual_boundary_cylinder_is_off_surface S.completion side (y,tm)
      let frame := actualEndMetricFrame S side (y.val,tm) hp anchor
      let color := fun z : ASDAdjoint.Fiber S.bundle q =>
        AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficientLinear S.bundle side q z)
      let J := CovariantSobolev.jetAt ASDAdjoint.AdjointModel
        S.metricData.metric S.nativeAdjoint.val a 1 q
      let H := SphereIntegration.nativeConeExtendedHessian Kb hNu.ne' anchor
        (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
      hessianRead sigma (WithLp.toLp 2
        (fun alpha : Fin 2 → Fin 4 => color (J (fun j => frame (alpha j))))) =
        eta tm.val • FixedCone.fieldCoordinates Kb (nu : ℝ) anchor
          (FixedCone.smoothNativeField Kb (H u)) y := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro _P side anchor Kb B a ha u eta hRead y tm ht q hp frame color J H
  obtain ⟨f,hTemporal,hSpatial,hCoordinates⟩ :=
    original_smooth_rank_one_end_slice_has_its_same_smooth_extended_field
      S.bundle S.adjoint side tm a ha
  have hSlice : signedBoundarySlice sigma f = eta tm.val • u :=
    same_signed_boundary_coordinates_recover_the_original_field Kb hNu.ne' anchor
      sigma hSign (eta tm.val) u f (fun b =>
        (hCoordinates (nu : ℝ) anchor b).trans (hRead (b,tm) ht))
  have hRows := original_signed_end_hessian_has_its_literal_native_first_jet_rows
    S hGeom hNu sigma a ha side anchor tm ht f hTemporal hSpatial y
  have hHessian : H (signedBoundarySlice sigma f) = eta tm.val • H u := by
    rw [hSlice,map_smul]
  dsimp only at hRows
  rw [hHessian] at hRows
  rw [← same_original_boundary_coordinates_smul Kb (nu : ℝ) anchor (eta tm.val) (H u) y]
  have hPair (i j : Fin 4) :
      (fun z : Fin 2 => frame (![i,j] z)) = ![frame i,frame j] := by
    funext z
    fin_cases z <;> rfl
  have hZero :
      (hessianRead sigma (WithLp.toLp 2
        (fun alpha : Fin 2 → Fin 4 => color (J (fun z => frame (alpha z)))))) 0 =
      ∑ l : Fin 3, color (J ![frame l.succ,frame l.succ]) := by
    change (∑ l : Fin 3, color (J (fun z => frame (![l.succ,l.succ] z)))) = _
    apply Finset.sum_congr rfl
    intro l _
    exact congrArg (fun vv => color (J vv)) (hPair l.succ l.succ)
  have hSucc (j : Fin 3) :
      (hessianRead sigma (WithLp.toLp 2
        (fun alpha : Fin 2 → Fin 4 => color (J (fun z => frame (alpha z)))))) j.succ =
      -(sigma • color (J ![frame j.succ,frame 0])) +
        (color (J ![frame (SphereIntegration.coneHodgeFirst j).succ,
          frame (SphereIntegration.coneHodgeSecond j).succ]) -
        color (J ![frame (SphereIntegration.coneHodgeSecond j).succ,
          frame (SphereIntegration.coneHodgeFirst j).succ])) := by
    change -(sigma • color (J (fun z => frame (![j.succ,0] z)))) +
      (color (J (fun z => frame (![(SphereIntegration.coneHodgeFirst j).succ,
        (SphereIntegration.coneHodgeSecond j).succ] z))) -
        color (J (fun z => frame (![(SphereIntegration.coneHodgeSecond j).succ,
          (SphereIntegration.coneHodgeFirst j).succ] z)))) = _
    exact congrArg₂ (fun x y => -(sigma • x) + y)
      (congrArg (fun vv => color (J vv)) (hPair j.succ 0))
      (congrArg₂ (fun x y => x - y)
        (congrArg (fun vv => color (J vv))
          (hPair (SphereIntegration.coneHodgeFirst j).succ (SphereIntegration.coneHodgeSecond j).succ))
        (congrArg (fun vv => color (J vv))
          (hPair (SphereIntegration.coneHodgeSecond j).succ (SphereIntegration.coneHodgeFirst j).succ)))
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [hZero]
    exact hRows.1.symm
  · rw [hSucc]
    fin_cases j <;> exact (hRows.2 _).symm

end Pro002V004.OriginalFixedStripNativeHessianRow

end -- enclosing noncomputable section for OriginalFixedStripNativeHessianRow

/- Original namespace unit: OriginalFixedStripReferencePointwise -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators Matrix
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002V004.OriginalSignedEndCoefficientAlgebra
open Pro002V004.OriginalFixedStripNativeTimeRow
open Pro002V004.OriginalFixedStripNativeHessianRow
open Pro002V004.OriginalEndJetCoefficientMaps
open Pro002V004.OriginalEndPrincipalNorm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalFixedStripReferencePointwise
universe u

set_option maxHeartbeats 8000000 in
/-- The actual unweighted reference principal term of a literal fixed-strip
lift is controlled by the same original boundary Hessian graph. The
orientation premise is the literal point identity supplied by the retained
end geometry, and neither native first derivative is estimated circularly. -/
theorem the_same_literal_strip_lift_has_the_original_reference_principal_majorant
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hNu : 0 < (nu : ℝ)) (sigma : ℝ) (hSign : sigma = 1 ∨ sigma = -1) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    ∀ (side : Bool) (anchor : Circle),
      let Kb := ASDGeometry.endKnot (K := K) side
      let B := KnotHolonomy.Family.KnotComplement.Complement Kb
    ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
    ∀ (u : FixedCone.SmoothExtended Kb) (eta : ℝ → ℝ), ContDiff ℝ ∞ eta →
      (∀ (p : B × ↥Completion.PositiveTime), 1 < p.2.val →
        actualEndRankOneCoefficients S.bundle side (nu : ℝ) anchor a p =
          eta p.2.val • temporalSignedRead sigma
            (FixedCone.fieldCoordinates Kb (nu : ℝ) anchor
              (FixedCone.smoothNativeField Kb u) p.1)) →
    ∀ (y : B) (tm : ↥Completion.PositiveTime) (ht : 1 < tm.val),
      let q := actualEndMap S.completion side (y,tm)
      let hp := actual_boundary_cylinder_is_off_surface S.completion side (y,tm)
      let frame := actualEndMetricFrame S side (y.val,tm) hp anchor
      (if 0 < ASDGeometry.orientationForm S.completion q frame then (1 : ℝ) else -1) = sigma →
      let H := SphereIntegration.nativeConeExtendedHessian Kb hNu.ne' anchor
        (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
      ‖nativeFirstRows (preferredOrientationSign S.completion q)
        (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) a 1 q)‖ ≤
        ‖deriv eta tm.val‖ * ‖FixedCone.fieldCoordinates Kb (nu : ℝ) anchor
          (FixedCone.smoothNativeField Kb u) y‖ +
        ‖eta tm.val‖ * ‖FixedCone.fieldCoordinates Kb (nu : ℝ) anchor
          (FixedCone.smoothNativeField Kb (H u)) y‖ := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro _P side anchor Kb B a ha u eta hEta hRead y tm ht q hp frame hOrientation H
  let Tb : ASDAdjoint.CovariantTensor S.bundle 2 :=
    AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint a ha 1
  have hTb (z : P) w : Tb z w = CovariantSobolev.jetAt ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val a 1 z w :=
    congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint a ha 1 z) w
  have hTbRead := same_first_tensor_read_is_the_original_first_jet S a Tb hTb
    (ASDGeometry.endPoint S.completion side (y.val,tm) hp)
  have hOrientation' :
      (if 0 < ASDGeometry.orientationForm S.completion
        (ASDGeometry.endPoint S.completion side (y.val,tm) hp)
        (actualEndMetricFrame S side (y.val,tm) hp anchor) then (1 : ℝ) else -1) = sigma :=
    hOrientation
  have hNormRaw := the_original_native_first_rows_have_the_exact_actual_end_principal_norm
    S hGeom hNu side (y.val,tm) ht hp anchor Tb
  dsimp only at hNormRaw
  have hReadNorm := congrArg (fun v =>
    ‖nativeFirstRows (preferredOrientationSign S.completion
      (ASDGeometry.endPoint S.completion side (y.val,tm) hp)) v‖) hTbRead
  have hNorm := hReadNorm.symm.trans hNormRaw
  rw [hOrientation'] at hNorm
  simp only [hTb] at hNorm
  let color := fun z : ASDAdjoint.Fiber S.bundle q =>
    AdjointModelIdentification.modelIdentification.val
      (originalActualAdjointEndCoefficientLinear S.bundle side q z)
  let J := CovariantSobolev.jetAt ASDAdjoint.AdjointModel
    S.metricData.metric S.nativeAdjoint.val a 1 q
  let arr : FirstArray (E := SU2HilbertTrace.HilbertSU2) :=
    WithLp.toLp 2 (fun alpha => color (J (fun j => frame (alpha j))))
  let dt : SU2OneForm.RealForm := WithLp.toLp 2 (fun i => color (J ![frame 0,frame i]))
  let f := FixedCone.fieldCoordinates Kb (nu : ℝ) anchor (FixedCone.smoothNativeField Kb u)
  let g := FixedCone.fieldCoordinates Kb (nu : ℝ) anchor (FixedCone.smoothNativeField Kb (H u))
  have hTime : dt = deriv eta tm.val • temporalSignedRead sigma (f y) :=
    a_literal_fixed_strip_lift_has_the_same_native_temporal_first_row
      S hGeom hNu.ne' side anchor a ha f eta hEta sigma hRead y tm ht
  have hSpatial : hessianRead sigma arr = eta tm.val • g y :=
    a_literal_fixed_strip_lift_has_the_same_original_boundary_hessian
      S hGeom hNu sigma hSign side anchor a ha u eta hRead y tm ht
  have hSignedTime : temporalSignedRead sigma dt = deriv eta tm.val • f y := by
    rw [hTime]
    change (temporalSignedLinear sigma)
      (deriv eta tm.val • temporalSignedRead sigma (f y)) = _
    rw [map_smul]
    change deriv eta tm.val • temporalSignedRead sigma (temporalSignedRead sigma (f y)) = _
    rw [temporalSignedRead_involution sigma hSign]
  have hRows := same_signed_temporal_and_boundary_rows_have_the_exact_four_dimensional_matrix
    sigma hSign (fun i j => color (J ![frame i,frame j]))
  have hPair (i j : Fin 4) : arr ![i,j] = color (J ![frame i,frame j]) := by
    change color (J (fun z => frame (![i,j] z))) = _
    apply congrArg (fun v => color (J v))
    funext z
    fin_cases z <;> rfl
  have hBoundary : hessianRead sigma arr =
      WithLp.toLp 2 (Fin.cases
        (∑ i : Fin 3, color (J ![frame i.succ,frame i.succ]))
        (fun i : Fin 3 => -(sigma • color (J ![frame i.succ,frame 0])) +
          (color (J ![frame (SphereIntegration.coneHodgeFirst i).succ,
              frame (SphereIntegration.coneHodgeSecond i).succ]) -
            color (J ![frame (SphereIntegration.coneHodgeSecond i).succ,
              frame (SphereIntegration.coneHodgeFirst i).succ])))) := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (∑ j : Fin 3, arr ![j.succ,j.succ]) = _
      exact Finset.sum_congr rfl (fun (j : Fin 3) _ => hPair j.succ j.succ)
    · change -(sigma • arr ![j.succ,0]) +
        (arr ![(SphereIntegration.coneHodgeFirst j).succ,(SphereIntegration.coneHodgeSecond j).succ] -
          arr ![(SphereIntegration.coneHodgeSecond j).succ,(SphereIntegration.coneHodgeFirst j).succ]) = _
      rw [hPair,hPair,hPair]
      rfl
  dsimp only at hRows
  rw [← hBoundary] at hRows
  change sigma • temporalSignedRead sigma dt + hessianRead sigma arr = _ at hRows
  rw [hSignedTime,hSpatial] at hRows
  have hTotal :
      ‖nativeFirstRows (preferredOrientationSign S.completion q)
        (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) a 1 q)‖ =
      ‖sigma • (deriv eta tm.val • f y) + eta tm.val • g y‖ :=
    hNorm.trans (congrArg norm hRows.symm)
  rw [hTotal]
  have hSigma : ‖sigma‖ = 1 := by rcases hSign with rfl | rfl <;> norm_num
  calc
    ‖sigma • (deriv eta tm.val • f y) + eta tm.val • g y‖ ≤
        ‖sigma • (deriv eta tm.val • f y)‖ + ‖eta tm.val • g y‖ := norm_add_le _ _
    _ = _ := by rw [norm_smul,norm_smul,norm_smul,hSigma,one_mul]

end Pro002V004.OriginalFixedStripReferencePointwise

end -- enclosing noncomputable section for OriginalFixedStripReferencePointwise
