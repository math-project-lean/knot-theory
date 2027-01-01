import KnotHolonomy.ContractRevision20261020.NativeWeakDerivativeTestLimits
import KnotHolonomy.ContractRevision20261020.NativeChartTensorCommutatorTestLimits
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorCommutatorJetStep
import KnotHolonomy.ContractRevision20261020.NativeLocalL2LimitMembership

/-! The actual weak derivative of the SAME actual tensor bracket. The
candidate is the literal native Leibniz polynomial in the SAME a,b,da,db,
and its original weak relation is obtained from one smooth approximating
pair. Highest products require only L¹ compact-test convergence; L²
membership is an estimate on the same explicit final polynomial. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors CovariantSobolev CovariantWeakSobolev

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {dim : ℕ} (basis : Module.Basis (Fin dim) ℝ AdjointModel)
  (g : ASDGeometry.Metric G) (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- Literal Leibniz polynomial in the same four actual tensor fields.
The explicit reindex maps retain each original differentiated slot. -/
def nativeWeakTensorCommutatorDerivative {p r : ℕ}
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r)
    (da : ASDAdjoint.CovariantTensor E (p+1)) (db : ASDAdjoint.CovariantTensor E (r+1)) :
    ASDAdjoint.CovariantTensor E ((p+r)+1) :=
  nativeTensorReindex (nativeCommLeftDerivativeReindex p r) (nativeTensorCommutator E da b) +
    nativeTensorReindex (nativeCommRightDerivativeReindex p r) (nativeTensorCommutator E a db)

theorem nativeWeakTensorCommutatorDerivative_of_smooth_limits {p r : ℕ}
    (aN : ℕ → ASDAdjoint.CovariantTensor E p)
    (bN : ℕ → ASDAdjoint.CovariantTensor E r)
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r)
    (da : ASDAdjoint.CovariantTensor E (p+1)) (db : ASDAdjoint.CovariantTensor E (r+1)) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (haN : ∀ N, SmoothTensor AdjointModel (aN N))
      (hbN : ∀ N, SmoothTensor AdjointModel (bN N))
      (hconvA : ∀ q index out (C : Set (Model 4)), IsCompact C →
        C ⊆ chartDomain AdjointModel (V := Fiber E) q →
        Tendsto (fun N => eLpNorm (tensorCoefficient AdjointModel basis (aN N) q index out -
          tensorCoefficient AdjointModel basis a q index out) 2 (volume.restrict C)) atTop (𝓝 0))
      (hconvB : ∀ q index out (C : Set (Model 4)), IsCompact C →
        C ⊆ chartDomain AdjointModel (V := Fiber E) q →
        Tendsto (fun N => eLpNorm (tensorCoefficient AdjointModel basis (bN N) q index out -
          tensorCoefficient AdjointModel basis b q index out) 2 (volume.restrict C)) atTop (𝓝 0))
      (hconvDA : ∀ q index out (C : Set (Model 4)), IsCompact C →
        C ⊆ chartDomain AdjointModel (V := Fiber E) q →
        Tendsto (fun N => eLpNorm (tensorCoefficient AdjointModel basis
          (nativeCovariantTensor AdjointModel g Dref.val (aN N) (haN N)) q index out -
          tensorCoefficient AdjointModel basis da q index out) 2 (volume.restrict C)) atTop (𝓝 0))
      (hconvDB : ∀ q index out (C : Set (Model 4)), IsCompact C →
        C ⊆ chartDomain AdjointModel (V := Fiber E) q →
        Tendsto (fun N => eLpNorm (tensorCoefficient AdjointModel basis
          (nativeCovariantTensor AdjointModel g Dref.val (bN N) (hbN N)) q index out -
          tensorCoefficient AdjointModel basis db q index out) 2 (volume.restrict C)) atTop (𝓝 0))
      (hproduct : ∀ q index out, LocallyL2 (chartDomain AdjointModel (V := Fiber E) q)
        (tensorCoefficient AdjointModel basis (nativeTensorCommutator E a b) q index out))
      (hleft : ∀ q index out, LocallyL2 (chartDomain AdjointModel (V := Fiber E) q)
        (tensorCoefficient AdjointModel basis (nativeTensorCommutator E da b) q index out))
      (hright : ∀ q index out, LocallyL2 (chartDomain AdjointModel (V := Fiber E) q)
        (tensorCoefficient AdjointModel basis (nativeTensorCommutator E a db) q index out)),
      WeakCovariantDerivative AdjointModel g Dref.val basis (nativeTensorCommutator E a b)
        (nativeWeakTensorCommutatorDerivative E a b da db) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro haN hbN hconvA hconvB hconvDA hconvDB hproduct hleft hright
  let daN : ℕ → ASDAdjoint.CovariantTensor E (p+1) :=
    fun N => nativeCovariantTensor AdjointModel g Dref.val (aN N) (haN N)
  let dbN : ℕ → ASDAdjoint.CovariantTensor E (r+1) :=
    fun N => nativeCovariantTensor AdjointModel g Dref.val (bN N) (hbN N)
  have hdaN (N : ℕ) : SmoothTensor AdjointModel (daN N) :=
    nativeCovariantTensor_smooth AdjointModel basis g Dref.val Dref.property.1 (aN N) (haN N)
  have hdbN (N : ℕ) : SmoothTensor AdjointModel (dbN N) :=
    nativeCovariantTensor_smooth AdjointModel basis g Dref.val Dref.property.1 (bN N) (hbN N)
  have haN2 N q index out := nativeSmoothTensorCoefficient_locallyL2
    AdjointModel basis (aN N) (haN N) q index out
  have hbN2 N q index out := nativeSmoothTensorCoefficient_locallyL2
    AdjointModel basis (bN N) (hbN N) q index out
  have hdaN2 N q index out := nativeSmoothTensorCoefficient_locallyL2
    AdjointModel basis (daN N) (hdaN N) q index out
  have hdbN2 N q index out := nativeSmoothTensorCoefficient_locallyL2
    AdjointModel basis (dbN N) (hdbN N) q index out
  have ha q index out := nativeLocallyL2_of_eLpNorm_sub_tendsto
    (chartDomain AdjointModel (V := Fiber E) q)
    (fun N => tensorCoefficient AdjointModel basis (aN N) q index out)
    (tensorCoefficient AdjointModel basis a q index out)
    (fun N => haN2 N q index out) (hconvA q index out)
  have hb q index out := nativeLocallyL2_of_eLpNorm_sub_tendsto
    (chartDomain AdjointModel (V := Fiber E) q)
    (fun N => tensorCoefficient AdjointModel basis (bN N) q index out)
    (tensorCoefficient AdjointModel basis b q index out)
    (fun N => hbN2 N q index out) (hconvB q index out)
  have hda q index out := nativeLocallyL2_of_eLpNorm_sub_tendsto
    (chartDomain AdjointModel (V := Fiber E) q)
    (fun N => tensorCoefficient AdjointModel basis (daN N) q index out)
    (tensorCoefficient AdjointModel basis da q index out)
    (fun N => hdaN2 N q index out) (hconvDA q index out)
  have hdb q index out := nativeLocallyL2_of_eLpNorm_sub_tendsto
    (chartDomain AdjointModel (V := Fiber E) q)
    (fun N => tensorCoefficient AdjointModel basis (dbN N) q index out)
    (tensorCoefficient AdjointModel basis db q index out)
    (fun N => hdbN2 N q index out) (hconvDB q index out)
  let leftN : ℕ → ASDAdjoint.CovariantTensor E ((p+r)+1) := fun N =>
    nativeTensorReindex (nativeCommLeftDerivativeReindex p r) (nativeTensorCommutator E (daN N) (bN N))
  let rightN : ℕ → ASDAdjoint.CovariantTensor E ((p+r)+1) := fun N =>
    nativeTensorReindex (nativeCommRightDerivativeReindex p r) (nativeTensorCommutator E (aN N) (dbN N))
  let left := nativeTensorReindex (nativeCommLeftDerivativeReindex p r) (nativeTensorCommutator E da b)
  let right := nativeTensorReindex (nativeCommRightDerivativeReindex p r) (nativeTensorCommutator E a db)
  have hlN N q index out := nativeSmoothTensorCoefficient_locallyL2
    AdjointModel basis (leftN N)
      (nativeTensorReindex_smooth AdjointModel _ _
        (nativeTensorCommutator_smooth E J (daN N) (bN N) (hdaN N) (hbN N))) q index out
  have hrN N q index out := nativeSmoothTensorCoefficient_locallyL2
    AdjointModel basis (rightN N)
      (nativeTensorReindex_smooth AdjointModel _ _
        (nativeTensorCommutator_smooth E J (aN N) (dbN N) (haN N) (hdbN N))) q index out
  have hl q index out : LocallyL2 (chartDomain AdjointModel (V := Fiber E) q)
      (tensorCoefficient AdjointModel basis left q index out) :=
    hleft q (fun i => index (nativeCommLeftDerivativeReindex p r i)) out
  have hr q index out : LocallyL2 (chartDomain AdjointModel (V := Fiber E) q)
      (tensorCoefficient AdjointModel basis right q index out) :=
    hright q (fun i => index (nativeCommRightDerivativeReindex p r i)) out
  have hconv := nativeTensorCommutator_testTendsto_of_localL2_limits E J basis
    aN bN a b haN2 hbN2 ha hb hconvA hconvB
  have hlconv : nativeTensorTestTendsto AdjointModel basis leftN left :=
    nativeTensorTestTendsto_reindex AdjointModel basis (nativeCommLeftDerivativeReindex p r)
      _ _ (nativeTensorCommutator_testTendsto_of_localL2_limits E J basis
        daN bN da b hdaN2 hbN2 hda hb hconvDA hconvB)
  have hrconv : nativeTensorTestTendsto AdjointModel basis rightN right :=
    nativeTensorTestTendsto_reindex AdjointModel basis (nativeCommRightDerivativeReindex p r)
      _ _ (nativeTensorCommutator_testTendsto_of_localL2_limits E J basis
        aN dbN a db haN2 hdbN2 ha hdb hconvA hconvDB)
  have hderiv N :
      WeakCovariantDerivative AdjointModel g Dref.val basis
        (nativeTensorCommutator E (aN N) (bN N)) (leftN N+rightN N) := by
    have h := nativeCovariantTensor_weakDerivative AdjointModel basis g Dref.val Dref.property.1
      (nativeTensorCommutator E (aN N) (bN N))
      (nativeTensorCommutator_smooth E J (aN N) (bN N) (haN N) (hbN N))
    rw [nativeTensorCommutator_covariantTensor_eq_reindex E J g Aref Dref
      (aN N) (bN N) (haN N) (hbN N)] at h
    exact h
  exact nativeWeakCovariantDerivative_of_test_limits AdjointModel basis g Dref.val Dref.property.1
    (fun N => nativeTensorCommutator E (aN N) (bN N)) (fun N => leftN N+rightN N)
    (nativeTensorCommutator E a b) (left+right) hderiv hproduct
    (fun q index out => nativeTensorCoefficient_add_locallyL2 AdjointModel basis left right
      q index out (hl q index out) (hr q index out)) hconv
    (nativeTensorTestTendsto_add AdjointModel basis leftN rightN left right hlN hrN hl hr hlconv hrconv)

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
