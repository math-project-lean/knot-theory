import KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverLinear
import KnotHolonomy.ContractRevision20261030.ActualCanonicalChartL2Map
import KnotHolonomy.ContractRevision20261021.FaithfulCompletion

/-!
SOURCE_ONLY: not elaborated or kernel checked.

A fixed real linear scalar readout of the original H0 normal cover has
a bounded L2 map on every compact cover subset. Consequently its actual
compact-test pairing is continuous on the original H0 carrier. The
original normal cover measure, including its axis null set, is retained.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualCanonicalCoverScalarTests
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverLinear

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

variable (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk)
  (P : Set (Model 4)) (hP : IsCompact P)
  (hPU : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
  (p : ℕ)
  (C : (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) →L[ℝ] ℝ)

def actualCoverScalarL2Map :
    OriginalTensorSobolevModule S p 0 →L[ℝ] Lp ℝ 2 (volume.restrict P) :=
  (C.compLpL 2 (volume.restrict P)).comp (actualCoverJetMap S hS q0 s P hP hPU p 0 0)

theorem actualCoverScalarL2Map_ae (v : OriginalTensorSobolevModule S p 0) :
    (actualCoverScalarL2Map S hS q0 s P hP hPU p C v : Model 4 → ℝ) =ᵐ[volume.restrict P]
      fun z => C (canonicalCoverTensor S hS s p 0 v 0 z) := by
  filter_upwards [C.coeFn_compLpL (actualCoverJetMap S hS q0 s P hP hPU p 0 0 v),
    actualCoverJetMap_ae S hS q0 s P hP hPU p 0 0 v] with z hz hv
  exact hz.trans (congrArg C hv)

include q0 hP hPU in
theorem actualCoverScalar_testPairing_continuous
    (test : Model 4 → ℝ) (htest : ContinuousOn test P)
    (hsupport : ∀ z, z ∉ P → test z = 0) :
    Continuous (fun v : OriginalTensorSobolevModule S p 0 =>
      ∫ z, C (canonicalCoverTensor S hS s p 0 v 0 z)*test z) := by
  let ht := nativeContinuousOn_compact_memLp P hP test htest
  have he (v : OriginalTensorSobolevModule S p 0) :
      inner ℝ (actualCoverScalarL2Map S hS q0 s P hP hPU p C v) (ht.toLp test) =
      ∫ z, C (canonicalCoverTensor S hS s p 0 v 0 z)*test z := by
    let hf := C.comp_memLp' (canonicalCoverTensor_memLp S hS q0 s P hP hPU p 0 v 0)
    have hv : actualCoverScalarL2Map S hS q0 s P hP hPU p C v =
        hf.toLp (fun z => C (canonicalCoverTensor S hS s p 0 v 0 z)) := by
      apply Lp.ext
      exact (actualCoverScalarL2Map_ae S hS q0 s P hP hPU p C v).trans
        (MemLp.coeFn_toLp hf).symm
    rw [hv,nativeL2Pairing_toLp_eq]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => by rw [hsupport z hz,mul_zero])
  have hc : Continuous (fun v : OriginalTensorSobolevModule S p 0 =>
      inner ℝ (actualCoverScalarL2Map S hS q0 s P hP hPU p C v) (ht.toLp test)) :=
    (actualCoverScalarL2Map S hS q0 s P hP hPU p C).continuous.inner continuous_const
  simpa only [he] using hc

#print axioms actualCoverScalarL2Map_ae
#print axioms actualCoverScalar_testPairing_continuous
end KnotHolonomy.ContractRevision20261030.ActualCanonicalCoverScalarTests
end
