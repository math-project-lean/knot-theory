import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeFrames
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! The original smooth native connection controls its ORIGINAL fixed-chart
coefficients. Its smoothness field is global; a genuine smooth bump first
extends each local section, and native locality then identifies the same
connection's result. Local coefficient regularity is proved, not assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

/-- The actual fixed native fiber frame is smooth on its actual base set. -/
theorem nativeFrameSection_contMDiffOn {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
    (q : M) (l : Fin r) :
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨x, frameSection F b q l x⟩ : TotalSpace F V))
      (trivializationAt F V q).baseSet := by
  let e := trivializationAt F V q
  intro x hx
  rw [e.contMDiffWithinAt_section _ hx]
  have hc : ContMDiffWithinAt (𝓡 n) 𝓘(ℝ, F) ∞
      (fun _ : M => b l) e.baseSet x := contMDiffWithinAt_const
  apply hc.congr
  · intro y hy
    change (e ⟨y, e.symm y (b l)⟩).2 = b l
    have h := congrArg (fun t : M × F => t.2) (e.apply_mk_symm hy (b l))
    exact h
  · change (e ⟨x, e.symm x (b l)⟩).2 = b l
    have h := congrArg (fun t : M × F => t.2) (e.apply_mk_symm hx (b l))
    exact h

variable (A : CovariantDerivative (𝓡 n) F V)

/-- Global smoothness of the genuine native connection implies the needed
local regularity on every actual smooth local section. -/
theorem nativeSmoothConnection_contMDiffAt_of_local
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (s : (x : M) → V x) (U : Set M) (hU : IsOpen U)
    (hs : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨x, s x⟩ : TotalSpace F V)) U)
    (q : M) (hq : q ∈ U) :
    ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n →L[ℝ] F)) ∞
      (fun x => (⟨x, A s x⟩ :
        TotalSpace (Model n →L[ℝ] F) (fun y => TangentSpace (𝓡 n) y →L[ℝ] V y))) q := by
  obtain ⟨psi, _, hpsi⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) q).mem_iff.mp (hU.mem_nhds hq)
  have hscaled : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨x, ((psi : M → ℝ) • s) x⟩ : TotalSpace F V)) :=
    ContMDiffOn.smul_section_of_tsupport psi.contMDiff.contMDiffOn hU hpsi hs
  have hderivative := hA.contMDiff.contMDiff (σ := (psi : M → ℝ) • s)
    (by simpa using hscaled.contMDiffOn)
  have heq : ∀ᶠ x in 𝓝 q, ((psi : M → ℝ) • s) x = s x := by
    filter_upwards [psi.eventuallyEq_one] with x hx
    simp only [Pi.smul_apply', hx, Pi.one_apply, one_smul]
  have hnative : ∀ᶠ x in 𝓝 q, A ((psi : M → ℝ) • s) x = A s x := by
    filter_upwards [hU.mem_nhds hq, heq.eventually_nhds] with x hx heqx
    exact A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hscaled x).mdifferentiableAt (by simp))
      (((hs x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      (by simp) heqx
  apply ((contMDiffOn_univ.mp hderivative) q).congr_of_eventuallyEq
  filter_upwards [hnative] with x hx
  exact congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] V x =>
    (⟨x, L⟩ : TotalSpace (Model n →L[ℝ] F)
      (fun y => TangentSpace (𝓡 n) y →L[ℝ] V y))) hx.symm

variable {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

theorem nativeSmoothConnection_frame_contMDiffAt
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (q x : M) (l : Fin r) (hx : x ∈ (trivializationAt F V q).baseSet) :
    ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n →L[ℝ] F)) ∞
      (fun y => (⟨y, A (frameSection F b q l) y⟩ :
        TotalSpace (Model n →L[ℝ] F) (fun z => TangentSpace (𝓡 n) z →L[ℝ] V z))) x :=
  nativeSmoothConnection_contMDiffAt_of_local F A hA (frameSection F b q l)
    (trivializationAt F V q).baseSet (trivializationAt F V q).open_baseSet
    (nativeFrameSection_contMDiffOn F b q l) x hx

/-- Literal native connection coefficients are continuous on the common
fixed chart, as required for the actual weak integration-by-parts relation. -/
theorem nativeConnectionCoefficient_continuousOn
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (q : M) (i : Fin n) (out input : Fin r) :
    ContinuousOn (connectionCoefficient F A b q i out input)
      (chartDomain (n := n) F (V := V) q) := by
  letI : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  let e := trivializationAt F V q
  let et := trivializationAt (Model n) (TangentSpace (𝓡 n)) q
  let X : VectorField (n := n) (M := M) :=
    fun x => et.symm x (EuclideanSpace.basisFun (Fin n) ℝ i)
  have hXon : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, X x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n))))
      et.baseSet := by
    intro x hx
    rw [et.contMDiffWithinAt_section _ hx]
    have hc : ContMDiffWithinAt (𝓡 n) 𝓘(ℝ, Model n) ∞
        (fun _ : M => EuclideanSpace.basisFun (Fin n) ℝ i) et.baseSet x :=
      contMDiffWithinAt_const
    apply hc.congr
    · intro y hy
      change (et ⟨y, et.symm y (EuclideanSpace.basisFun (Fin n) ℝ i)⟩).2 = _
      have h := congrArg (fun t : M × Model n => t.2)
        (et.apply_mk_symm hy (EuclideanSpace.basisFun (Fin n) ℝ i))
      exact h
    · change (et ⟨x, et.symm x (EuclideanSpace.basisFun (Fin n) ℝ i)⟩).2 = _
      have h := congrArg (fun t : M × Model n => t.2)
        (et.apply_mk_symm hx (EuclideanSpace.basisFun (Fin n) ℝ i))
      exact h
  have hfixed : ContinuousOn
      (fun z => b.repr (e ⟨(extChartAt (𝓡 n) q).symm z,
        A (frameSection F b q input) ((extChartAt (𝓡 n) q).symm z)
          (X ((extChartAt (𝓡 n) q).symm z))⟩).2 out)
      (chartDomain (n := n) F (V := V) q) := by
    intro z hz
    let x := (extChartAt (𝓡 n) q).symm z
    have hxt : x ∈ et.baseSet := by
      simpa only [x, et, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        (extChartAt (𝓡 n) q).map_target hz.1
    have hXat := (hXon x hxt).contMDiffAt (et.open_baseSet.mem_nhds hxt)
    have hs := (nativeSmoothConnection_frame_contMDiffAt F A b hA q x input hz.2).clm_bundle_apply hXat
    have hc := (e.contMDiffAt_section_iff hz.2).mp hs
    have hscalar : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun y => b.repr (e ⟨y, A (frameSection F b q input) y (X y)⟩).2 out) x :=
      (b.coord out).toContinuousLinearMap.contMDiffAt.comp x hc
    have hinverse :=
      (contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 n) (n := ∞) q hz.1).contMDiffAt ((isOpen_extChartAt_target q).mem_nhds hz.1)
    exact (hscalar.comp z hinverse).continuousAt.continuousWithinAt
  apply hfixed.congr
  intro z hz
  have hxt : (extChartAt (𝓡 n) q).symm z ∈ et.baseSet := by
    simpa only [et, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt (𝓡 n) q).map_target hz.1
  have hframe : chartFrame q z i = X ((extChartAt (𝓡 n) q).symm z) := by
    rw [chartFrame_eq_native_symmL q z hz.1 i, et.symmL_apply (R := ℝ) hxt]
  simp only [connectionCoefficient, hframe]
  rfl

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
