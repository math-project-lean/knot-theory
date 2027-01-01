import KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
import KnotHolonomy.ContractRevision20261020.NativeEndHilbertAlongMap

/-! Continuous evaluation of the SAME actual tensor and original end
Hilbert frame.  Only continuity in the already retained fixed tensor
charts is needed; no smooth representative of a rough field is requested. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ContinuousTensorEndReadout
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeFixedChartTensorAssembly NativeCovariantCalculus

section TensorEvaluation
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {N : Type*} [TopologicalSpace N]

theorem continuousTensor_along_continuousAt {r : ℕ}
    (T : Tensor (n := n) (V := V) r)
    (hT : ∀ a, ContinuousOn (nativeFixedChartModelTensor F a T)
      (nativeTensorChartBase (n := n) F (V := V) a))
    (f : N → M) (x0 : N) (hf : ContinuousAt f x0)
    (X : Fin r → (x : N) → TangentSpace (𝓡 n) (f x))
    (hX : ∀ j, ContinuousAt
      (fun x => (⟨f x,X j x⟩ : TangentBundle (𝓡 n) M)) x0) :
    ContinuousAt (fun x => (⟨f x,T (f x) (fun j => X j x)⟩ : TotalSpace F V)) x0 := by
  let q := f x0
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) q
  let eV := trivializationAt F V q
  have hc (j : Fin r) : ContinuousAt (fun x => (e ⟨f x,X j x⟩).2) x0 :=
    (FiberBundle.continuousAt_totalSpace (Model n) _).mp (hX j) |>.2
  have hC := ((hT q).continuousAt
    ((nativeTensorChartBase_isOpen F q).mem_nhds (nativeTensorChartBase_self F q))).comp hf
  have hv := hC.eval (continuousAt_pi.mpr hc)
  apply (FiberBundle.continuousAt_totalSpace F _).mpr
  refine ⟨hf,?_⟩
  apply hv.congr_of_eventuallyEq
  filter_upwards [hf ((nativeTensorChartBase_isOpen (n := n) F (V := V) q).mem_nhds
    (nativeTensorChartBase_self (n := n) F (V := V) q))] with x hx
  have hxt := nativeTensorChartBase_tangent F q (f x) hx
  have ht (j : Fin r) : e.symmL ℝ (f x) ((e ⟨f x,X j x⟩).2) = X j x := by
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hxt,
      e.symmL_continuousLinearMapAt hxt]
  change (eV ⟨f x,T (f x) (fun j => X j x)⟩).2 =
    eV.continuousLinearMapAt ℝ (f x)
      (T (f x) (fun j => e.symmL ℝ (f x) ((e ⟨f x,X j x⟩).2)))
  simp only [ht,eV.continuousLinearMapAt_apply_of_mem ℝ hx.2]
end TensorEvaluation

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open ASDSectors ASDAdjoint NativeEndFrameRegularity NativeEndAdjointConnection
open NativeProductEndAdjointFrame NativeProductEndHilbertConnection NativeEndHilbertAlongMap
open NativeCurvatureUniqueness PositiveWeightSupply NativeEndParameterGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    {N : Type*} [TopologicalSpace N]

include J in
theorem nativeEndAdjointValue_along_continuousAt (side : Bool)
    (f : N → ASDGeometry.Complement G) (A : (x : N) → Fiber E (f x))
    (x0 : N) (hend : (f x0).val ∈ actualEndOpen G side) (v : SU2Model) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ContinuousAt (fun x => (⟨f x,A x⟩ : TotalSpace AdjointModel (Fiber E))) x0 →
    ContinuousAt (fun x => nativeEndAdjointValue E side (f x) (A x) v) x0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI := originalSmoothBundle E
  letI := endTrivialization_memAtlas E side
  intro hA
  have hf : ContinuousAt f x0 := (FiberBundle.continuousAt_totalSpace AdjointModel _).mp hA |>.1
  obtain ⟨s,hs,hsv⟩ := exists_globalEndFrameConstant E side (f x0) hend v
  have hEnd : ContinuousAt
      (fun x => (⟨f x,(AdjointFiber.toEnd _ (A x)).restrictScalars ℝ⟩ :
        TotalSpace (SU2Model →L[ℝ] SU2Model)
          (fun q => E.Fiber q →L[ℝ] E.Fiber q))) x0 :=
    (J.inclusion_smooth _).continuousAt.comp hA
  have hsmap : ContinuousAt
      (fun x => (⟨f x,s (f x)⟩ : TotalSpace SU2Model E.Fiber)) x0 :=
    (hs (f x0)).continuousAt.comp hf
  have hvalue := hEnd.clm_bundle_apply hsmap
  have hb : (⟨f x0,AdjointFiber.toEnd _ (A x0) (s (f x0))⟩ :
      TotalSpace SU2Model E.Fiber) ∈ (endTrivialization E side).source :=
    (endTrivialization E side).mem_source.mpr (endOpen_mem_endTrivialization E side _ hend)
  have htriv := ((endTrivialization E side).continuousOn _ hb).continuousAt
    ((endTrivialization E side).open_source.mem_nhds hb)
  have hcomp : ContinuousAt
      (fun x : N => (endTrivialization E side)
        (⟨f x,AdjointFiber.toEnd _ (A x) (s (f x))⟩ :
          TotalSpace SU2Model E.Fiber)) x0 :=
    ContinuousAt.comp (f := fun x : N =>
      (⟨f x,AdjointFiber.toEnd _ (A x) (s (f x))⟩ : TotalSpace SU2Model E.Fiber))
      htriv hvalue
  have hc := hcomp.snd
  apply hc.congr_of_eventuallyEq
  filter_upwards [hf hsv,hf ((physicalEndOpen G side).isOpen.mem_nhds hend)] with x hx hxend
  rw [endTrivialization_apply E side (f x)]
  rw [← hx]
  exact nativeEndAdjointValue_action E side (f x) hxend (A x) (s (f x))

include J in
theorem nativeEndHilbertCoefficient_along_continuousAt (side : Bool)
    (f : N → ASDGeometry.Complement G) (A : (x : N) → Fiber E (f x))
    (x0 : N) (hend : (f x0).val ∈ actualEndOpen G side) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ContinuousAt (fun x => (⟨f x,A x⟩ : TotalSpace AdjointModel (Fiber E))) x0 →
    ContinuousAt (fun x => nativeEndHilbertCoefficient E side (f x) (A x)) x0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hA
  have h0 := nativeEndAdjointValue_along_continuousAt E J side f A x0 hend
    (EuclideanSpace.basisFun (Fin 2) ℂ 0) hA
  have h1 := nativeEndAdjointValue_along_continuousAt E J side f A x0 hend
    (EuclideanSpace.basisFun (Fin 2) ℂ 1) hA
  exact nativeEndHilbertReadout.continuous.continuousAt.comp (h0.prodMk h1)

theorem continuousTensor_end_readout_continuousAt {r : ℕ} (side : Bool)
    (T : CovariantTensor E r)
    (hT : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      ∀ a, ContinuousOn (nativeFixedChartModelTensor AdjointModel a T)
        (nativeTensorChartBase (n := 4) AdjointModel (V := Fiber E) a))
    (f : N → ASDGeometry.Complement G) (x0 : N) (hf : ContinuousAt f x0)
    (hend : (f x0).val ∈ actualEndOpen G side)
    (X : Fin r → (x : N) → TangentSpace (𝓡 4) (f x))
    (hX : ∀ j, ContinuousAt
      (fun x => (⟨f x,X j x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) x0) :
    ContinuousAt (fun x => nativeEndHilbertCoefficient E side (f x)
      (T (f x) (fun j => X j x))) x0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  exact nativeEndHilbertCoefficient_along_continuousAt E J side f
    (fun x => T (f x) (fun j => X j x)) x0 hend
    (continuousTensor_along_continuousAt AdjointModel T hT f x0 hf X hX)

#print axioms continuousTensor_along_continuousAt
#print axioms continuousTensor_end_readout_continuousAt
end KnotHolonomy.ContractRevision20261029.ContinuousTensorEndReadout
end
