import KnotHolonomy.ContractRevision20261030.ActualReferencePairGenuineLocalGain
import KnotHolonomy.ContractRevision20261030.ActualH0SmoothOrbifoldRepresentative

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY: no Lean execution or axiom inspection has been performed.

The genuine-forcing local gain already controls every finite order of
the SAME frozen H0 value rows. Apply only the original fixed inverse
frame, coefficient by coefficient, to recover the canonical rank-one
scalar readouts. This is the coordinate consequence of the already
proved normal tensor / ordinary array frozen expansions; it needs no
orthonormality assumption on the original coefficient basis.

The existing actual all-finite smooth assembly then gives one smooth
physical rank-one tensor and the original full-cover orbifold lifts,
with the original deck law, representing exactly the same H0 value.
For homogeneous kernels use the zero element of the genuine TARGET
core; this says nothing about a zero configuration being a Solution.

Global finite covariant jet integrability and actual high-core/range
admission remain separate obligations. No global Sobolev regularity,
support condition, maximal/minimal domain equality or new final Input
is assumed. Every finite-order Q is selected before D0, x and y.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairCanonicalSmooth
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeModelScalarCoordinates
open NativeOriginalComplementAnchor
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
open KnotHolonomy.ContractRevision20261029
open ActualCanonicalCoverLinear ActualCanonicalChartLinear ActualFrozenTwoTensorTrace
open ActualNormalOneFormJetExpansion ActualNormalCoulombValueL2 ActualNormalFrozenScalarUnits
open ActualOrdinaryMaximalL2 ActualOrdinaryLowerRows
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualReferencePairClosure
open ActualH0OrdinaryReadouts ActualH0NormalReadouts
open ActualReferencePairOrdinaryWeak ActualReferencePairNormalWeak
open ActualReferencePairGenuineLocalGain ActualGenuineTargetRangeApproximation
open ActualH0SmoothOrbifoldRepresentative

private theorem localFourier_order_mono {U : Set (Model 4)} {f : Model 4 → ℝ}
    {s t : ℝ} (hf : nativeLocalFourierSobolev U f s) (hst : t ≤ s) :
    nativeLocalFourierSobolev U f t :=
  ⟨hf.1,fun psi hpsi hc hsub hLp => (hf.2 psi hpsi hc hsub hLp).mono hst⟩

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

private theorem normalCanonical_from_frozen
    (s : Completion.Surface d) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (v : OriginalTensorSobolevModule S 1 0)
    (index : Fin 1 → Fin 4) (out : Fin coefficientDimension) (z : Model 4) :
    canonicalCoverScalarCoefficient S hS s 1 0 v 0 index out z =
      ∑ j : Fin 4, nativeNormalFrozenFrameInverse S s z0 j (index 0)*
        actualH0NormalFrozenValue S hS s z0 v j out z := by
  let e : Fin 4 → ℝ := fun i =>
    canonicalCoverScalarCoefficient S hS s 1 0 v 0 (fun _ => i) out z
  have hf (j : Fin 4) : actualH0NormalFrozenValue S hS s z0 v j out z =
      fixedMatrixFrame e (nativeNormalFrozenFrameMatrix S s z0) j := by
    simp only [actualH0NormalFrozenValue,actualNormalFrozenScalarCoefficient,
      actualNormalOneFormFrozenComponent,fixedMatrixFrame,e,
      canonicalCoverScalarCoefficient,nativeModelScalarTensorCoefficient,
      NativeModelCovariantPartials.actualModelTensorCoefficient,
      map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
    rfl
  have hinv := fixedMatrixFrame_inverse e
    (nativeNormalFrozenFrameMatrix S s z0) (nativeNormalFrozenFrameInverse S s z0)
    (nativeNormalFrozenFrame_matrix_inverse S s z0 hz0).1 (index 0)
  have hi : index = fun _ => index 0 := by
    funext i
    fin_cases i
    rfl
  calc
    _ = e (index 0) := by dsimp only [e]; rw [hi]; rfl
    _ = ∑ j : Fin 4, nativeNormalFrozenFrameInverse S s z0 j (index 0)*
        fixedMatrixFrame e (nativeNormalFrozenFrameMatrix S s z0) j := by
      simpa only [smul_eq_mul] using hinv.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← hf j]

private theorem ordinaryCanonical_from_frozen
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (v : OriginalTensorSobolevModule S 1 0)
    (index : Fin 1 → Fin 4) (out : Fin coefficientDimension) (z : Model 4) :
    actualCanonicalChartScalar S hS q 1 0 0 index out v z =
      ∑ j : Fin 4, nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0 j (index 0)*
        actualH0OrdinaryFrozenValue S hS q z0 v j out z := by
  let e : Fin 4 → ℝ := fun i => actualCanonicalChartScalar S hS q 1 0 0 (fun _ => i) out v z
  have hf (j : Fin 4) : actualH0OrdinaryFrozenValue S hS q z0 v j out z =
      fixedMatrixFrame e (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0) j := by
    change (∑ i : Fin 4, nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0 i j *
      actualCanonicalChartScalar S hS q 1 0 0 (fun _ => i) out v z) =
        ∑ i : Fin 4, nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0 i j • e i
    simp only [smul_eq_mul,e]
  have hinv := fixedMatrixFrame_inverse e
    (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0)
    (nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0)
    (nativeFrozenChartFrame_matrix_inverse S.completion S.metricData.metric q z0 hz0).1 (index 0)
  have hi : index = fun _ => index 0 := by
    funext i
    fin_cases i
    rfl
  calc
    _ = e (index 0) := by dsimp only [e]; rw [hi]; rfl
    _ = ∑ j : Fin 4, nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0 j (index 0)*
        fixedMatrixFrame e (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0) j := by
      simpa only [smul_eq_mul] using hinv.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← hf j]

private theorem normalCanonical_localFourier_of_frozen
    (s : Completion.Surface d) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (v : OriginalTensorSobolevModule S 1 0) (Q : Set (Model 4)) (hQ : IsOpen Q) (t : ℝ)
    (hf : ∀ j out, nativeLocalFourierSobolev Q (actualH0NormalFrozenValue S hS s z0 v j out) t)
    (index : Fin 1 → Fin 4) (out : Fin coefficientDimension) :
    nativeLocalFourierSobolev Q (canonicalCoverScalarCoefficient S hS s 1 0 v 0 index out) t := by
  have he : canonicalCoverScalarCoefficient S hS s 1 0 v 0 index out = fun z =>
      ∑ j : Fin 4, nativeNormalFrozenFrameInverse S s z0 j (index 0)*
        actualH0NormalFrozenValue S hS s z0 v j out z :=
    funext (normalCanonical_from_frozen S hS s z0 hz0 v index out)
  rw [he]
  apply nativeLocalFourierSobolev_finsetSum
  intro j
  exact nativeLocalFourierSobolev_mul_contDiffOn hQ (hf j out) contDiffOn_const

private theorem ordinaryCanonical_localFourier_of_frozen
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (v : OriginalTensorSobolevModule S 1 0) (Q : Set (Model 4)) (hQ : IsOpen Q) (t : ℝ)
    (hf : ∀ j out, nativeLocalFourierSobolev Q (actualH0OrdinaryFrozenValue S hS q z0 v j out) t)
    (index : Fin 1 → Fin 4) (out : Fin coefficientDimension) :
    nativeLocalFourierSobolev Q (actualCanonicalChartScalar S hS q 1 0 0 index out v) t := by
  have he : actualCanonicalChartScalar S hS q 1 0 0 index out v = fun z =>
      ∑ j : Fin 4, nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0 j (index 0)*
        actualH0OrdinaryFrozenValue S hS q z0 v j out z :=
    funext (ordinaryCanonical_from_frozen S hS q z0 hz0 v index out)
  rw [he]
  apply nativeLocalFourierSobolev_finsetSum
  intro j
  exact nativeLocalFourierSobolev_mul_contDiffOn hQ (hf j out) contDiffOn_const

variable {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta S.weight)

include hS hphi in
/-- Every original canonical normal coefficient, on the full cover.
The actual PDE has already supplied the all-finite frozen row bound. -/
theorem actualReferencePairNormal_canonical_local_allOrders_of_genuine_output
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (k : ℕ) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ z0 ∈ Q ∧
      Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart ∧
      ∀ (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
        actualGraphRealizes S (fun _ => 0) D0 →
        ∀ (x : actualReferencePairSpace S D0) (y : actualGraphTarget S),
          y ∈ actualGenuineHighTargetCore S →
          actualReferencePairOutput S D0 x = actualHighToBaseTarget S y →
          ∀ (index : Fin 1 → Fin 4) (out : Fin coefficientDimension),
            nativeLocalFourierSobolev Q
              (canonicalCoverScalarCoefficient S hS s 1 0 (actualReferencePairValue S D0 x) 0
                index out) (k : ℝ) := by
  obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ := actualReferencePairNormal_local_allOrders_of_genuine_output
    S hS hphi q0 s z0 hz0 k
  refine ⟨Q,hQ,hzQ,hQU,?_⟩
  intro D0 hD0 x y hy hout index out
  have hf (j : Fin 4) (o : Fin coefficientDimension) :
      nativeLocalFourierSobolev Q
        (actualH0NormalFrozenValue S hS s z0 (actualReferencePairValue S D0 x) j o) (k : ℝ) :=
    localFourier_order_mono (hgain D0 hD0 x y hy hout j o) (by linarith)
  exact normalCanonical_localFourier_of_frozen S hS s z0 hz0
    (actualReferencePairValue S D0 x) Q hQ (k : ℝ) hf index out

include hS hphi in
/-- The SAME ordinary canonical coefficients. The inverse frame is
fixed at z0, hence only constant coefficient multiplication is used. -/
theorem actualReferencePairOrdinary_canonical_local_allOrders_of_genuine_output
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ chartDomain AdjointModel (V := Fiber S.bundle) q) (k : ℕ) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ z0 ∈ Q ∧
      Q ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q ∧
      ∀ (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
        actualGraphRealizes S (fun _ => 0) D0 →
        ∀ (x : actualReferencePairSpace S D0) (y : actualGraphTarget S),
          y ∈ actualGenuineHighTargetCore S →
          actualReferencePairOutput S D0 x = actualHighToBaseTarget S y →
          ∀ (index : Fin 1 → Fin 4) (out : Fin coefficientDimension),
            nativeLocalFourierSobolev Q
              (actualCanonicalChartScalar S hS q 1 0 0 index out (actualReferencePairValue S D0 x))
              (k : ℝ) := by
  obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ := actualReferencePairOrdinary_local_allOrders_of_genuine_output
    S hS hphi q z0 hz0 k
  refine ⟨Q,hQ,hzQ,hQU,?_⟩
  intro D0 hD0 x y hy hout index out
  have hf (j : Fin 4) (o : Fin coefficientDimension) :
      nativeLocalFourierSobolev Q
        (actualH0OrdinaryFrozenValue S hS q z0 (actualReferencePairValue S D0 x) j o) (k : ℝ) :=
    localFourier_order_mono (hgain D0 hD0 x y hy hout j o) (by linarith)
  exact ordinaryCanonical_localFourier_of_frozen S hS q z0 hz0.1
    (actualReferencePairValue S D0 x) Q hQ (k : ℝ) hf index out

include hS hphi in
/-- Actual smooth representative and the actual full-axis orbifold
condition for a low solution with genuine smooth original forcing.
There is no local-regularity premise left in this statement. -/
theorem actualReferencePair_genuine_output_exists_orbifold_smooth
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (x : actualReferencePairSpace S D0) (y : actualGraphTarget S)
    (hy : y ∈ actualGenuineHighTargetCore S)
    (hout : actualReferencePairOutput S D0 x = actualHighToBaseTarget S y) :
    ∃ T : CovariantTensor S.bundle 1,
      SmoothTensor AdjointModel T ∧ OrbifoldSmoothTensor S.bundle S.atlas 1 T ∧
      PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1) (actualReferencePairValue S D0 x) T := by
  apply actualCanonicalH0_allFinite_exists_orbifold_smooth S hS (actualReferencePairValue S D0 x)
  · intro q index out z0 hz0 k
    obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ :=
      actualReferencePairOrdinary_canonical_local_allOrders_of_genuine_output
        S hS hphi q z0 hz0 k
    exact ⟨Q,hQ,hzQ,hQU,hgain D0 hD0 x y hy hout index out⟩
  · intro s index out z0 hz0 k
    obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ :=
      actualReferencePairNormal_canonical_local_allOrders_of_genuine_output
        S hS hphi (nativeOriginalComplementAnchor S.completion) s z0 hz0 k
    exact ⟨Q,hQ,hzQ,hQU,hgain D0 hD0 x y hy hout index out⟩

include hS hphi in
/-- The same conclusion for the actual low kernel. Zero here is only
the genuine target core's zero vector, not an assumed ASD Solution. -/
theorem actualReferencePair_output_zero_exists_orbifold_smooth
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (x : actualReferencePairSpace S D0)
    (hout : actualReferencePairOutput S D0 x = 0) :
    ∃ T : CovariantTensor S.bundle 1,
      SmoothTensor AdjointModel T ∧ OrbifoldSmoothTensor S.bundle S.atlas 1 T ∧
      PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1) (actualReferencePairValue S D0 x) T := by
  apply actualReferencePair_genuine_output_exists_orbifold_smooth S hS hphi D0 hD0 x 0
    (actualGenuineHighTargetCore S).zero_mem
  simpa only [map_zero] using hout

#print axioms actualReferencePairNormal_canonical_local_allOrders_of_genuine_output
#print axioms actualReferencePairOrdinary_canonical_local_allOrders_of_genuine_output
#print axioms actualReferencePair_genuine_output_exists_orbifold_smooth
#print axioms actualReferencePair_output_zero_exists_orbifold_smooth
end KnotHolonomy.ContractRevision20261030.ActualReferencePairCanonicalSmooth
end
