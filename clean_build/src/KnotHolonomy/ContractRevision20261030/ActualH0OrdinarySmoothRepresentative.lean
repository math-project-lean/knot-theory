import KnotHolonomy.ContractRevision20261030.ActualAllFiniteLocalSmoothRepresentative
import KnotHolonomy.ContractRevision20261030.ActualCanonicalH0PhysicalReadout
import KnotHolonomy.ContractRevision20261021.FixedChartSmoothAssembly

/-!
SOURCE_ONLY: no elaboration/kernel receipt exists.

Ordinary-chart gluing for the SAME original H0 tensor. Finite-order local
Fourier regularity is an intermediate analytic output, still to be supplied
by the genuine-forcing or homogeneous equation. It is not a new contract
assumption. The neighborhoods may depend on the finite order.

Local cutoffs below only turn one chart representative into a globally
smooth test tensor for the gluing argument. They impose no support
condition on the resulting physical tensor or original core, and they
are not an end cutoff or a maximal/minimal density argument.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualH0OrdinarySmoothRepresentative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricVolume
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.FixedChartSmoothAssembly
open KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverLinear
open KnotHolonomy.ContractRevision20261029.ActualCanonicalChartLinear
open KnotHolonomy.ContractRevision20261030.ActualCanonicalH0PhysicalReadout
open KnotHolonomy.ContractRevision20261030.ActualAllFiniteLocalSmoothRepresentative

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

include hS in
private theorem smooth_tensor_eq_on_of_actual_ae
    (p : ℕ) (A B : CovariantTensor S.bundle p)
    (hA : SmoothTensor AdjointModel A) (hB : SmoothTensor AdjointModel B)
    (W : Set (ASDGeometry.Complement S.completion)) (hW : IsOpen W)
    (hAE : ∀ᵐ x ∂S.measure, x ∈ W → A x = B x) :
    ∀ x ∈ W, A x = B x := by
  intro x hx
  let U : Set (Model 4) := chartDomain AdjointModel (V := Fiber S.bundle) x
  let Q : Set (Model 4) := U ∩ (extChartAt (𝓡 4) x).symm ⁻¹' W
  let z0 : Model 4 := extChartAt (𝓡 4) x x
  have hU : IsOpen U := nativeWeakChartDomain_isOpen AdjointModel (V := Fiber S.bundle) x
  have hInverse : ContinuousOn (extChartAt (𝓡 4) x).symm U :=
    (continuousOn_extChartAt_symm x).mono (fun _ hz => hz.1)
  have hQ : IsOpen Q := hInverse.isOpen_inter_preimage hU hW
  have hz0U : z0 ∈ U := nativeTensorChartBase_chart_mem AdjointModel x x
    (nativeTensorChartBase_self AdjointModel x)
  have hz0left : (extChartAt (𝓡 4) x).symm z0 = x := extChartAt_to_inv (I := 𝓡 4) x
  have hz0Q : z0 ∈ Q := by
    refine ⟨hz0U,?_⟩
    change (extChartAt (𝓡 4) x).symm z0 ∈ W
    rw [hz0left]
    exact hx
  have hchart := (actual_ae_iff_nativeWeakChart_ae S.completion S.metricData.metric S.measure
    AdjointModel (V := Fiber S.bundle) hS.volume _).mp hAE x
  have hcoeff (index : Fin p → Fin 4) (out : Fin coefficientDimension) :
      tensorCoefficient AdjointModel coefficientBasis A x index out z0 =
        tensorCoefficient AdjointModel coefficientBasis B x index out z0 := by
    have hae : tensorCoefficient AdjointModel coefficientBasis A x index out =ᵐ[
        volume.restrict Q] tensorCoefficient AdjointModel coefficientBasis B x index out := by
      filter_upwards [ae_restrict_of_ae hchart,ae_restrict_mem hQ.measurableSet]
        with z hz hzQ
      have he := hz hzQ.1 hzQ.2
      dsimp only [tensorCoefficient]
      rw [he]
    exact Measure.eqOn_open_of_ae_eq hae hQ
      ((nativeSmoothTensorCoefficient_contDiffOn AdjointModel coefficientBasis A hA
        x index out).continuousOn.mono inter_subset_left)
      ((nativeSmoothTensorCoefficient_contDiffOn AdjointModel coefficientBasis B hB
        x index out).continuousOn.mono inter_subset_left) hz0Q
  have he := nativeTensor_eq_of_chartCoefficient_eq AdjointModel coefficientBasis A B x z0 hz0U hcoeff
  rw [hz0left] at he
  exact he

/-- A local smooth witness is made in the literal original fibers. The
Euclidean and manifold cutoffs equal one on one neighborhood, so its
physical AE value there is exactly the given H0 canonical tensor. -/
private theorem local_smooth_tensor_of_chart_representatives
    (p : ℕ) (v : OriginalTensorSobolevModule S p 0)
    (q : ASDGeometry.Complement S.completion)
    (c : (Fin p → Fin 4) → Fin coefficientDimension → Model 4 → ℝ)
    (hc : ∀ index out, ContDiffOn ℝ ∞ (c index out)
      (chartDomain AdjointModel (V := Fiber S.bundle) q))
    (hAE : ∀ index out, actualCanonicalChartScalar S hS q p 0 0 index out v =ᵐ[
      volume.restrict (chartDomain AdjointModel (V := Fiber S.bundle) q)] c index out) :
    ∃ W : Set (ASDGeometry.Complement S.completion), IsOpen W ∧ q ∈ W ∧
      ∃ A : CovariantTensor S.bundle p, SmoothTensor AdjointModel A ∧
        ∀ᵐ x ∂S.measure, x ∈ W → A x = actualCanonicalTensor S hS p 0 0 v x := by
  classical
  let U : Set (Model 4) := chartDomain AdjointModel (V := Fiber S.bundle) q
  let z0 : Model 4 := extChartAt (𝓡 4) q q
  have hU : IsOpen U := nativeWeakChartDomain_isOpen AdjointModel (V := Fiber S.bundle) q
  have hz0 : z0 ∈ U := nativeTensorChartBase_chart_mem AdjointModel q q
    (nativeTensorChartBase_self AdjointModel q)
  obtain ⟨D,hD,hzD,hDU⟩ := exists_compact_between isCompact_singleton hU
    (singleton_subset_iff.mpr hz0)
  have hzInt : z0 ∈ interior D := hzD (mem_singleton z0)
  obtain ⟨chi,hchi,hchiCompact,hchiU,hchiD,_⟩ := nativeCompactCutoff_exists D U hD hU hDU
  let cg : (Fin p → Fin 4) → Fin coefficientDimension → Model 4 → ℝ :=
    fun index out z => chi z*c index out z
  have hcg : ∀ index out, ContDiff ℝ ∞ (cg index out) := fun index out =>
    nativeLocalCutoff_contDiff U hU (c index out) (hc index out) chi hchi hchiU
  obtain ⟨psi,hpsi,_,hpsiSupport,hpsiOne,_⟩ :=
    exists_common_fixedChart_cutoff (n := 4) (p := p) AdjointModel (V := Fiber S.bundle) coefficientBasis q q
      (nativeTensorChartBase_self AdjointModel q)
  let A := cutoffFixedChartScalarTensor AdjointModel (V := Fiber S.bundle)
    coefficientBasis q cg psi
  have hA : SmoothTensor AdjointModel A :=
    cutoffFixedChartScalarTensor_smooth AdjointModel coefficientBasis q cg hcg psi hpsi hpsiSupport
  have hchart : ContinuousAt (extChartAt (𝓡 4) q) q :=
    (contMDiffAt_extChartAt (I := 𝓡 4) (n := ∞)).continuousAt
  have hnear : ∀ᶠ x in 𝓝 q,
      x ∈ nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) q ∧
        extChartAt (𝓡 4) q x ∈ interior D ∧ psi x = 1 := by
    filter_upwards [(nativeTensorChartBase_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) q).mem_nhds
      (nativeTensorChartBase_self AdjointModel q),
      hchart.eventually (isOpen_interior.mem_nhds hzInt),hpsiOne] with x hx hxD hxpsi
    exact ⟨hx,hxD,hxpsi⟩
  obtain ⟨W,hWsub,hW,hqW⟩ := mem_nhds_iff.mp hnear
  refine ⟨W,hW,hqW,A,hA,?_⟩
  have hall : ∀ᵐ z ∂volume, z ∈ U → ∀ index out,
      actualCanonicalChartScalar S hS q p 0 0 index out v z = c index out z :=
    (ae_restrict_iff' hU.measurableSet).mp
      (ae_all_iff.mpr (fun index => ae_all_iff.mpr (fun out => hAE index out)))
  have hlocal : ∀ᵐ x ∂S.measure,
      x ∈ (extChartAt (𝓡 4) q).source ∩ W →
        A x = actualCanonicalTensor S hS p 0 0 v x := by
    apply (actualCommonChart_predicate_ae_iff S.completion S.metricData.metric S.measure
      hS.volume q W (fun x => A x = actualCanonicalTensor S hS p 0 0 v x)).mpr
    filter_upwards [hall] with z hz
    intro hzin
    let x := (extChartAt (𝓡 4) q).symm z
    have hxW : x ∈ W := hzin.2
    have hxnear := hWsub hxW
    have hzU : z ∈ U := ⟨hzin.1,hxnear.1.2⟩
    have hchiOne : chi z = 1 := by
      apply hchiD z
      have h := hxnear.2.1
      dsimp only [x] at h
      rw [(extChartAt (𝓡 4) q).right_inv hzin.1] at h
      exact interior_subset h
    have hcoeff (index : Fin p → Fin 4) (out : Fin coefficientDimension) :
        tensorCoefficient AdjointModel coefficientBasis A q index out z =
          tensorCoefficient AdjointModel coefficientBasis
            (actualCanonicalTensor S hS p 0 0 v) q index out z := by
      change tensorCoefficient AdjointModel coefficientBasis
        (cutoffFixedChartScalarTensor AdjointModel coefficientBasis q cg psi) q index out z = _
      rw [cutoffFixedChartScalarTensor_coefficient AdjointModel coefficientBasis q cg psi z hzU]
      change psi x*(chi z*c index out z) = _
      rw [hxnear.2.2,hchiOne,one_mul,one_mul]
      exact (hz hzU index out).symm
    exact nativeTensor_eq_of_chartCoefficient_eq AdjointModel coefficientBasis A
      (actualCanonicalTensor S hS p 0 0 v) q z hzU hcoeff
  filter_upwards [hlocal] with x hx
  intro hxW
  exact hx ⟨(hWsub hxW).1.1,hxW⟩

/-- All ordinary finite local orders produce a SINGLE original
SmoothTensor representative of the same actual H0 class. No unproved
global jet-integrability or normal deck condition is used here. -/
theorem actualCanonicalH0_ordinary_exists_smooth
    (p : ℕ) (v : OriginalTensorSobolevModule S p 0)
    (hlocal : ∀ (q : ASDGeometry.Complement S.completion)
      (index : Fin p → Fin 4) (out : Fin coefficientDimension),
      ∀ x ∈ chartDomain AdjointModel (V := Fiber S.bundle) q, ∀ k : ℕ,
      ∃ Q : Set (Model 4), IsOpen Q ∧ x ∈ Q ∧
        Q ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q ∧
        nativeLocalFourierSobolev Q (actualCanonicalChartScalar S hS q p 0 0 index out v)
          (2*(k : ℝ)+3)) :
    ∃ T : CovariantTensor S.bundle p, SmoothTensor AdjointModel T ∧
      PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p 0 (fun _ => 1) v T := by
  classical
  have hpatch (q : ASDGeometry.Complement S.completion) :
      ∃ W : Set (ASDGeometry.Complement S.completion), IsOpen W ∧ q ∈ W ∧
        ∃ A : CovariantTensor S.bundle p, SmoothTensor AdjointModel A ∧
          ∀ᵐ x ∂S.measure, x ∈ W → A x = actualCanonicalTensor S hS p 0 0 v x := by
    choose c hc hAE using fun index out => actualLocalFourier_allFinite_exists_smooth
      (chartDomain AdjointModel (V := Fiber S.bundle) q)
      (actualCanonicalChartScalar S hS q p 0 0 index out v) (hlocal q index out)
    exact local_smooth_tensor_of_chart_representatives S hS p v q c hc hAE
  choose W hW hself A hA hAE using hpatch
  let T : CovariantTensor S.bundle p := fun x => A x x
  have hlocalEq (q x : ASDGeometry.Complement S.completion) (hx : x ∈ W q) :
      T x = A q x := by
    have hsame : ∀ᵐ y ∂S.measure, y ∈ W x ∩ W q → A x y = A q y := by
      filter_upwards [hAE x,hAE q] with y hyx hyq
      intro hy
      exact (hyx hy.1).trans (hyq hy.2).symm
    exact smooth_tensor_eq_on_of_actual_ae S hS p (A x) (A q) (hA x) (hA q)
      (W x ∩ W q) ((hW x).inter (hW q)) hsame x ⟨hself x,hx⟩
  have hT : SmoothTensor AdjointModel T := by
    apply nativeSmoothTensor_of_smoothGlobalContractions AdjointModel T
    intro X hX q
    have hAt := smoothTensor_contraction_contMDiffAt AdjointModel (A q) (hA q)
      q X (fun j => hX j q)
    apply hAt.congr_of_eventuallyEq
    filter_upwards [(hW q).mem_nhds (hself q)] with x hx
    exact congrArg (fun t => (⟨x,t (fun j => X j x)⟩ : TotalSpace AdjointModel (Fiber S.bundle)))
      (hlocalEq q x hx)
  have hsame : ∀ᵐ x ∂S.measure, T x = actualCanonicalTensor S hS p 0 0 v x := by
    apply actual_ae_of_commonChart_ae S.completion S.metricData.metric S.measure hS.volume
      W hW hself _
    intro q
    apply (actualCommonChart_predicate_ae_iff S.completion S.metricData.metric S.measure
      hS.volume q (W q) (fun x => T x = actualCanonicalTensor S hS p 0 0 v x)).mp
    filter_upwards [hAE q] with x hx
    intro hxW
    exact (hlocalEq q x hxW.2).trans (hx hxW.2)
  exact ⟨T,hT,originalPhysical_congr S p 0 (fun _ => 1) v
    (actualCanonicalTensor S hS p 0 0 v) T (actualCanonicalH0_physical S hS p v)
    (hsame.mono (fun _ hx => hx.symm))⟩

#print axioms actualCanonicalH0_ordinary_exists_smooth
end KnotHolonomy.ContractRevision20261030.ActualH0OrdinarySmoothRepresentative
end
