import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15ZeroPropagation

/- Actual GG15 production starting point, not GG15 completion. This constructs
the native sequential candidate and consumes its actual original-B stage ODE.
Zero curvature, commuting the remaining derivatives, and all-direction
parallelism are NOT assumed or asserted here. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.GaugeGeometry
open ASDAdjoint
local instance parallelInductionEndGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance parallelInductionEndSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d) (z : Model 4)


/- CONDITIONAL exact upstream elimination, not an unconditional physical
Cartan result or GG15 completion. No new SOURCE input is defined. -/
set_option maxHeartbeats 400000 in
theorem actual_prefix_basis_parallel_of_strictTail_curvature
    (hz : z ∈ actualStrictTail S p)
    (hflat : ∀ y ∈ actualStrictTail S p, ∀ v w : Model 4,
      actualCoverCurvatureOperator (actualReferenceCoverCoefficients S hS p) y v w = 0)
    (Q : ActualModelEnd) (δ : ℝ) (hδ : 0 < δ)
    (hD : 2*δ ≤ (GG14Data.ofActual S hS p z hz.1).clockRadius)
    (hbox : fixedNativeBox z (2*δ) ⊆ actualStrictTail S p) :
    ∀ m : ℕ, m ≤ 4 → ∀ i : Fin 4, i.val < m →
      ∀ a ∈ fixedClockBox δ,
        covariantDerivative (actualPrefixCoefficients S hS p z m)
          (nativePrefixFrame S hS p z Q m)
          (EuclideanSpace.basisFun (Fin 4) ℝ i) (nativeClockHomeomorph z a) = 0 := by
  intro m
  induction m with
  | zero =>
      intro hm i hi a ha
      omega
  | succ m ih =>
      intro hm i hi a ha
      let k : Fin 4 := ⟨m,by omega⟩
      have hδD : δ ≤ (GG14Data.ofActual S hS p z hz.1).clockRadius := by linarith
      have hx : nativeClockHomeomorph z a ∈ fixedNativeBox z
          (GG14Data.ofActual S hS p z hz.1).clockRadius :=
        fixedNativeBox_mono z hδD ⟨a,ha,rfl⟩
      by_cases hik : i.val = m
      · have hei : i = k := Fin.ext hik
        rw [hei]
        exact actual_prefix_current_covariant_zero S hS p z hz.1 Q k _ hx
      · have hilt : i.val < m := by omega
        have hprev : ∀ x ∈ fixedNativeBox z δ,
            covariantDerivative (actualPrefixCoefficients S hS p z k.val)
              (nativePrefixFrame S hS p z Q k.val)
              (EuclideanSpace.basisFun (Fin 4) ℝ i) x = 0 := by
          rintro x ⟨b,hb,rfl⟩
          exact ih (by omega) i hilt b hb
        exact actual_stage_zero_propagation_of_strictTail_curvature S hS p z hz hflat Q
          δ hδ hD hbox a ha k i hilt hprev

theorem nativePrefixLinear_four : nativePrefixLinear 4 = ContinuousLinearMap.id ℝ (Model 4) := by
  apply ContinuousLinearMap.ext
  intro x
  change nativeClockCLE.symm (prefixClockLinear 4 (nativeClockCLE x)) = x
  rw [prefixClockLinear_apply,prefixClock_four,ContinuousLinearEquiv.symm_apply_apply]

theorem affineNativeMap_four (x : Model 4) :
    affineNativeMap z (nativePrefixLinear 4) x = x := by
  rw [nativePrefixLinear_four]
  change z + (x-z) = x
  abel

theorem actualPrefixCoefficients_four :
    actualPrefixCoefficients S hS p z 4 = actualReferenceCoverCoefficients S hS p := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  change actualReferenceCoverCoefficients S hS p
    (affineNativeMap z (nativePrefixLinear 4) x) (nativePrefixLinear 4 v) = _
  rw [affineNativeMap_four,nativePrefixLinear_four]
  rfl

theorem actual_final_basis_parallel_of_strictTail_curvature
    (hz : z ∈ actualStrictTail S p)
    (hflat : ∀ y ∈ actualStrictTail S p, ∀ v w : Model 4,
      actualCoverCurvatureOperator (actualReferenceCoverCoefficients S hS p) y v w = 0)
    (Q : ActualModelEnd) (δ : ℝ) (hδ : 0 < δ)
    (hD : 2*δ ≤ (GG14Data.ofActual S hS p z hz.1).clockRadius)
    (hbox : fixedNativeBox z (2*δ) ⊆ actualStrictTail S p)
    (x : Model 4) (hx : x ∈ fixedNativeBox z δ) (i : Fin 4) :
    covariantDerivative (actualReferenceCoverCoefficients S hS p)
      (producedFrame S hS p z Q) (EuclideanSpace.basisFun (Fin 4) ℝ i) x = 0 := by
  rcases hx with ⟨a,ha,rfl⟩
  have h := actual_prefix_basis_parallel_of_strictTail_curvature S hS p z hz hflat
    Q δ hδ hD hbox 4 (le_refl _) i i.isLt a ha
  have hF : nativePrefixFrame S hS p z Q 4 = producedFrame S hS p z Q :=
    funext (fun y => nativePrefixFrame_four S hS p z Q y)
  rw [actualPrefixCoefficients_four,hF] at h
  exact h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.actual_prefix_basis_parallel_of_strictTail_curvature
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.actual_final_basis_parallel_of_strictTail_curvature
