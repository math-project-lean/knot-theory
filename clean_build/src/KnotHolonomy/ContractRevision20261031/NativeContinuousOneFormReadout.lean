import KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
import KnotHolonomy.ContractRevision20261020.NativeProductEndCoordinateChart
import KnotHolonomy.ContractRevision20261029.ActualEndSmoothTestReadout

/-!
Only the continuous readout needed to descend one local representative of
the SAME signed suspension. The original fixed tangent/fibre chart assembles
the one-form, and the original physical end Hilbert frame reads it back.
No derivative of the continuous coefficient field is requested.
SOURCE_ONLY until exact native and recursive-axiom validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261031.NativeContinuousOneFormReadout
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFixedChartTensorAssembly

section OneForm
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 4)]
  {N : Type*} [TopologicalSpace N]

theorem nativeFixedOneFormAssembly_along_continuousOn
    (a : M) (U : Set (Model 4))
    (c : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) F)
    (hc : ContinuousOn c U) (W : Set N) (f : N → M)
    (hf : ContinuousOn f W)
    (hb : ∀ p ∈ W, f p ∈ nativeTensorChartBase (n := 4) F (V := V) a)
    (hz : ∀ p ∈ W, extChartAt (𝓡 4) a (f p) ∈ U)
    (X : (p : N) → TangentSpace (𝓡 4) (f p))
    (hX : ContinuousOn
      (fun p => (⟨f p,X p⟩ : TangentBundle (𝓡 4) M)) W) :
    ContinuousOn (fun p => (⟨f p,
      nativeFixedChartTensorAssembly F a c (f p) (fun _ => X p)⟩ :
        TotalSpace F V)) W := by
  let e := trivializationAt F V a
  let et := trivializationAt (Model 4) (TangentSpace (𝓡 4)) a
  have hbt (p : N) (hp : p ∈ W) : f p ∈ et.baseSet :=
    nativeTensorChartBase_tangent (n := 4) F a (f p) (hb p hp)
  let xcoord (p : N) : Model 4 := (et ⟨f p,X p⟩).2
  have hxc : ContinuousOn xcoord W :=
    (et.continuousOn.comp hX (fun p hp => et.mem_source.mpr (hbt p hp))).snd
  have hchart : ContinuousOn (fun p => extChartAt (𝓡 4) a (f p)) W :=
    (continuousOn_extChartAt a).comp hf (fun p hp => (hb p hp).1)
  have hcc : ContinuousOn (fun p => c (extChartAt (𝓡 4) a (f p))) W :=
    hc.comp hchart hz
  have hslots : ContinuousOn (fun p => (fun _ : Fin 1 => xcoord p)) W :=
    continuousOn_pi.mpr (fun _ => hxc)
  let value (p : N) : F := c (extChartAt (𝓡 4) a (f p)) (fun _ => xcoord p)
  have hv : ContinuousOn value W :=
    continuous_eval.comp_continuousOn (hcc.prodMk hslots)
  have ha : ContinuousOn
      (fun p => (⟨f p,e.symm (f p) (value p)⟩ : TotalSpace F V)) W :=
    e.continuousOn_symm.comp (hf.prodMk hv) (fun p hp => ⟨(hb p hp).2,mem_univ _⟩)
  apply ha.congr
  intro p hp
  change (⟨f p,e.symmL ℝ (f p)
      (c (extChartAt (𝓡 4) a (f p))
        (fun _ => et.continuousLinearMapAt ℝ (f p) (X p)))⟩ : TotalSpace F V) = _
  rw [e.symmL_apply (hb p hp).2]
  simp only [et.continuousLinearMapAt_apply_of_mem ℝ (hbt p hp),value,xcoord]

end OneForm

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm
open ASDAdjoint
open NativeEndHilbertAlongMap NativeProductEndSmoothOneForm NativeEndParameterGeometry
open NativeProductEndTangentBasis NativeProductEndAdjointFrame
open NativeProductEndCoordinateChart PositiveWeightSupply NativeEndTranslation
open KnotHolonomy.ContractRevision20261021.ActualProductEndOneFormReadout
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261029.ActualEndSmoothTestReadout

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

theorem actualEndHilbertReadout_totalSpace_continuousAt (side : Bool)
    (x : TotalSpace AdjointModel (Fiber S.bundle))
    (hx : x.proj.val ∈ actualEndOpen S.completion side) :
    ContinuousAt (fun a : TotalSpace AdjointModel (Fiber S.bundle) =>
      nativeEndHilbertCoefficient S.bundle side a.proj a.2) x := by
  have h := nativeEndHilbertCoefficient_along_contMDiffAt S.bundle S.adjoint side
    (fun a : TotalSpace AdjointModel (Fiber S.bundle) => a.proj)
    (fun a => a.2) x hx contMDiffAt_id
  exact h.continuousAt

include hS in
theorem actualEndSignedAssemblyReadout_continuousOn
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (sign : ℝ) (a : ASDGeometry.Complement S.completion) (U : Set (Model 4))
    (c : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (hc : ContinuousOn c U) (W : Set (NativeEndProduct K side))
    (hb : ∀ p ∈ W, nativeProductEndPoint S.completion side p ∈
      nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) a)
    (hz : ∀ p ∈ W, extChartAt (𝓡 4) a (nativeProductEndPoint S.completion side p) ∈ U) :
    ContinuousOn (actualEndSignedTestReadout S.bundle nu circle0 sign side
      (nativeFixedChartTensorAssembly AdjointModel a c)) W := by
  let f := nativeProductEndPoint S.completion side
  let T : CovariantTensor S.bundle 1 :=
    nativeFixedChartTensorAssembly AdjointModel (V := Fiber S.bundle) a c
  have hcoord (i : Fin 4) : ContinuousOn (fun p : NativeEndProduct K side =>
      nativeEndHilbertCoefficient S.bundle side (f p)
        (T (f p) (fun _ => actualParallelEndFrame S.completion nu circle0 side anchor i (f p)))) W := by
    let X (p : NativeEndProduct K side) :=
      actualParallelEndFrame S.completion nu circle0 side anchor i (f p)
    have hX : ContinuousOn (fun p => (⟨f p,X p⟩ :
        TangentBundle (𝓡 4) (ASDGeometry.Complement S.completion))) W := by
      intro p hp
      exact ((actualParallelEndFrame_contMDiffAt S.completion nu circle0 side anchor
        S.metricData hS.metric i (f p) ⟨(p.1.val,p.2),rfl⟩).comp p
          (nativeProductEndPoint_contMDiff S.completion side p)).continuousAt.continuousWithinAt
    have hA := nativeFixedOneFormAssembly_along_continuousOn AdjointModel a U c hc W f
      (nativeProductEndPoint_contMDiff S.completion side).continuous.continuousOn hb hz X hX
    intro p hp
    have hread := actualEndHilbertReadout_totalSpace_continuousAt S side
      ⟨f p,T (f p) (fun _ => X p)⟩ ⟨(p.1.val,p.2),rfl⟩
    exact ContinuousAt.comp_continuousWithinAt
      (f := fun r : NativeEndProduct K side =>
        (⟨f r,T (f r) (fun _ => X r)⟩ : TotalSpace AdjointModel (Fiber S.bundle)))
      hread (hA p hp)
  have hactual (i : Fin 4) : ContinuousOn (fun p : NativeEndProduct K side =>
      actualOneFormCoordinates S.completion nu circle0 side (p.1.val,p.2)
        ((nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property)
        S.bundle (oneFormLinear T (f p)) i) W := by
    apply (hcoord i).congr
    intro p hp
    have hv := actualParallelEndFrame_atPoint S.completion nu circle0 side anchor p i
    change nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) _
        (oneFormLinear T (f p) (actualProductEndFrame S.completion nu circle0 side
          (p.1.val,p.2) _ i)) =
      nativeEndHilbertCoefficient S.bundle side (f p)
        (T (f p) (fun _ => actualParallelEndFrame S.completion nu circle0 side anchor i (f p)))
    rw [show actualParallelEndFrame S.completion nu circle0 side anchor i (f p) =
      actualProductEndFrame S.completion nu circle0 side (p.1.val,p.2) _ i from hv]
    exact (congrArg (nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) _)
      (oneFormLinear_apply T (f p) _)).trans
      (nativeEndHilbertCoefficient_product S.bundle side (p.1.val,p.2) _ _).symm
  have hsign : ContinuousOn (fun _ : NativeEndProduct K side => sign) W := continuousOn_const
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => SU2HilbertTrace.HilbertSU2)).symm.continuous.comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hsign.smul (hactual 0)
  · exact hactual j.succ

#print axioms nativeFixedOneFormAssembly_along_continuousOn
#print axioms actualEndHilbertReadout_totalSpace_continuousAt
#print axioms actualEndSignedAssemblyReadout_continuousOn
end KnotHolonomy.ContractRevision20261031.NativeContinuousOneFormReadout
end
