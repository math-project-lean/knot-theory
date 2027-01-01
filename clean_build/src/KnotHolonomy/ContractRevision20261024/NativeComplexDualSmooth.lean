import KnotHolonomy.ContractRevision20261024.NativeComplexDualEvaluation
import KnotHolonomy.ContractRevision20261024.NativeComplexLineCoordinates
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
Smoothness of the actual dual connection in the original Hom(TM,dual)
charts. The coordinate formula is derived from evaluation differentiation
and the original atlas; neither smoothness nor a connection formula is
assumed for the constructed dual operator.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeComplexDualSmooth
open NativeComplexBundleRealStructure NativeComplexGlobalFrame
open NativeComplexConnectionLocality NativeComplexHomEvaluation
open NativeComplexDualConnection NativeComplexDualEvaluation

def complexScalarLift : ℂ →L[ℝ] (ℂ →L[ℂ] ℂ) :=
  (ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)).restrictScalars ℝ

private theorem complex_restrict_smooth :
    ContMDiff 𝓘(ℝ, ℂ →L[ℂ] ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞
      (ContinuousLinearMap.restrictScalarsL ℂ ℂ ℂ ℝ ℝ) :=
  ContinuousLinearMap.contMDiff _

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : M → Type*} [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  [TopologicalSpace (TotalSpace ℂ V)] [FiberBundle ℂ V] [VectorBundle ℂ ℂ V]

local instance dualRealBundle : VectorBundle ℝ (ℂ →L[ℂ] ℂ) (fun p => V p →L[ℂ] ℂ) :=
  realVectorBundle

theorem dualOneFormCoordinates_apply_one
    (T : ∀ p, TangentSpace I p →L[ℝ] (V p →L[ℂ] ℂ)) (x y : M)
    (hy : y ∈ (trivializationAt ℂ V x).baseSet) (v : E) :
    (ContinuousLinearMap.inCoordinates E (TangentSpace I) (ℂ →L[ℂ] ℂ)
      (fun p => V p →L[ℂ] ℂ) x y x y (T y) v) 1 =
    T y ((trivializationAt E (TangentSpace I) x).symmL ℝ y v)
      ((trivializationAt ℂ V x).symmL ℂ y 1) := by
  let e := trivializationAt ℂ V x
  let ed := trivializationAt (ℂ →L[ℂ] ℂ) (fun p => V p →L[ℂ] ℂ) x
  have hyd : y ∈ ed.baseSet := by
    change y ∈ e.baseSet ∩ (trivializationAt ℂ (Bundle.Trivial M ℂ) x).baseSet
    exact ⟨hy, by trivial⟩
  change (ed.continuousLinearMapAt ℝ y
    (T y ((trivializationAt E (TangentSpace I) x).symmL ℝ y v))) 1 = _
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ ed hyd]
  have h := hom_coordinate_eval x y
    (T y ((trivializationAt E (TangentSpace I) x).symmL ℝ y v)) (e.symmL ℂ y 1) hy
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hy,
    e.continuousLinearMapAt_symmL hy] at h
  exact h

variable [∀ p, NormedSpace ℝ (V p)] [VectorBundle ℝ ℂ V]

theorem originalOneFormCoordinates_eval
    (A : ∀ p, TangentSpace I p →L[ℝ] V p) (f : ∀ p, V p →L[ℂ] ℂ) (x y : M)
    (hy : y ∈ (trivializationAt ℂ V x).baseSet) (v : E) :
    ((trivializationAt (ℂ →L[ℂ] ℂ) (fun p => V p →L[ℂ] ℂ) x)
      (⟨y, f y⟩ : TotalSpace (ℂ →L[ℂ] ℂ) (fun p => V p →L[ℂ] ℂ))).2
      (ContinuousLinearMap.inCoordinates E (TangentSpace I) ℂ V x y x y (A y) v) =
    f y (A y ((trivializationAt E (TangentSpace I) x).symmL ℝ y v)) := by
  let e := trivializationAt ℂ V x
  change ((trivializationAt (ℂ →L[ℂ] ℂ) (fun p => V p →L[ℂ] ℂ) x)
      (⟨y, f y⟩ : TotalSpace (ℂ →L[ℂ] ℂ) (fun p => V p →L[ℂ] ℂ))).2
    (e.continuousLinearMapAt ℝ y (A y ((trivializationAt E (TangentSpace I) x).symmL ℝ y v))) = _
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hy]
  exact hom_coordinate_eval x y (f y) _ hy

variable [FiniteDimensional ℝ E] [T2Space M]
  [∀ p, IsScalarTower ℝ ℂ (V p)] [ContMDiffVectorBundle ∞ ℂ V I]

theorem dualConnection_coordinates (b : CovariantDerivative I ℂ V)
    (hC : GlobalComplexLeibniz I b) (f : ∀ p, V p →L[ℂ] ℂ) (t : ∀ p, V p)
    (hf : ContMDiff I (I.prod 𝓘(ℝ, ℂ →L[ℂ] ℂ)) ∞
      (fun q => (⟨q, f q⟩ : TotalSpace (ℂ →L[ℂ] ℂ) (fun p => V p →L[ℂ] ℂ))))
    (ht : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (T% t))
    (x y : M) (hy : y ∈ (trivializationAt ℂ V x).baseSet)
    (hty : t y = (trivializationAt ℂ V x).symmL ℂ y 1) :
    ContinuousLinearMap.inCoordinates E (TangentSpace I) (ℂ →L[ℂ] ℂ)
      (fun p => V p →L[ℂ] ℂ) x y x y (dualConnection I b f y) =
    complexScalarLift.comp
      ((mvfderiv I (fun q => f q (t q)) y).comp
        ((trivializationAt E (TangentSpace I) x).symmL ℝ y) -
      ((((trivializationAt (ℂ →L[ℂ] ℂ) (fun p => V p →L[ℂ] ℂ) x)
        (⟨y, f y⟩ : TotalSpace (ℂ →L[ℂ] ℂ) (fun p => V p →L[ℂ] ℂ))).2).restrictScalars ℝ).comp
          (ContinuousLinearMap.inCoordinates E (TangentSpace I) ℂ V x y x y (b t y))) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro z
  have hd := dualConnection_evaluation I b hC f t hf ht y
    ((trivializationAt E (TangentSpace I) x).symmL ℝ y v)
  have hunit : (ContinuousLinearMap.inCoordinates E (TangentSpace I) (ℂ →L[ℂ] ℂ)
      (fun p => V p →L[ℂ] ℂ) x y x y (dualConnection I b f y) v) 1 =
      mvfderiv I (fun q => f q (t q)) y
        ((trivializationAt E (TangentSpace I) x).symmL ℝ y v) -
      f y (b t y ((trivializationAt E (TangentSpace I) x).symmL ℝ y v)) := by
    rw [dualOneFormCoordinates_apply_one I (dualConnection I b f) x y hy v, ← hty]
    exact eq_sub_of_add_eq hd.symm
  have hz := congrArg (fun L : ℂ →L[ℂ] ℂ => L z)
    (NativeComplexLineCoordinates.complexLineMap_eq_lsmul
      (ContinuousLinearMap.inCoordinates E (TangentSpace I) (ℂ →L[ℂ] ℂ)
        (fun p => V p →L[ℂ] ℂ) x y x y (dualConnection I b f y) v))
  change _ = _ * z at hz
  rw [hz, hunit]
  change _ = (mvfderiv I (fun q => f q (t q)) y
      ((trivializationAt E (TangentSpace I) x).symmL ℝ y v) -
    ((trivializationAt (ℂ →L[ℂ] ℂ) (fun p => V p →L[ℂ] ℂ) x)
      (⟨y, f y⟩ : TotalSpace (ℂ →L[ℂ] ℂ) (fun p => V p →L[ℂ] ℂ))).2
      (ContinuousLinearMap.inCoordinates E (TangentSpace I) ℂ V x y x y (b t y) v)) * z
  rw [originalOneFormCoordinates_eval I (b t) f x y hy v]

theorem dualConnection_contMDiff (b : CovariantDerivative I ℂ V)
    (hB : b.ContMDiffCovariantDerivative ∞) (hC : GlobalComplexLeibniz I b) :
    (dualConnection I b).ContMDiffCovariantDerivative ∞ := by
  refine ⟨⟨?_⟩⟩
  intro f hf
  have hfs : ContMDiff I (I.prod 𝓘(ℝ, ℂ →L[ℂ] ℂ)) ∞
      (fun q => (⟨q, f q⟩ : TotalSpace (ℂ →L[ℂ] ℂ) (fun p => V p →L[ℂ] ℂ))) :=
    contMDiffOn_univ.mp (by simpa using hf)
  apply ContMDiff.contMDiffOn
  intro x
  rw [Bundle.contMDiffAt_section]
  change ContMDiffAt I 𝓘(ℝ, E →L[ℝ] (ℂ →L[ℂ] ℂ)) ∞
    (fun y => ContinuousLinearMap.inCoordinates E (TangentSpace I) (ℂ →L[ℂ] ℂ)
      (fun p => V p →L[ℂ] ℂ) x y x y (dualConnection I b f y)) x
  let t := smoothFrame I (V := V) x
  have ht : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (T% t) := smoothFrame_contMDiff I x
  have hft := contMDiff_eval I hfs ht
  have hd : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℂ) ∞
      (fun y => (mvfderiv I (fun q => f q (t q)) y).comp
        ((trivializationAt E (TangentSpace I) x).symmL ℝ y)) x := by
    apply ((hft x).mfderiv_const (m := ∞) (by simp)).congr_of_eventuallyEq
    filter_upwards [] with y
    apply ContinuousLinearMap.ext
    intro v
    simp [inTangentCoordinates, ContinuousLinearMap.inCoordinates]
    rfl
  have hbt : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
      (fun q => (⟨q, b t q⟩ : TotalSpace (E →L[ℝ] ℂ) (fun p => TangentSpace I p →L[ℝ] V p))) :=
    contMDiffOn_univ.mp (hB.contMDiff.contMDiff (by simpa using ht.contMDiffOn))
  have hbc := (Bundle.contMDiffAt_section (IB := I) x).mp (hbt x)
  change ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℂ) ∞
    (fun y => ContinuousLinearMap.inCoordinates E (TangentSpace I) ℂ V x y x y (b t y)) x at hbc
  have hfc := (Bundle.contMDiffAt_section (IB := I) x).mp (hfs x)
  have hfr := (complex_restrict_smooth _).comp x hfc
  have hL : ContMDiffAt I 𝓘(ℝ, ℂ →L[ℝ] (ℂ →L[ℂ] ℂ)) ∞
      (fun _ : M => complexScalarLift) x := contMDiffAt_const
  apply (hL.clm_comp (hd.sub (hfr.clm_comp hbc))).congr_of_eventuallyEq
  filter_upwards [smoothFrame_trivialization_germ I (V := V) x,
    (trivializationAt ℂ V x).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt ℂ V x)]
    with y hty hy
  exact dualConnection_coordinates I b hC f t hfs ht x y hy hty

end KnotHolonomy.ContractRevision20261024.NativeComplexDualSmooth
