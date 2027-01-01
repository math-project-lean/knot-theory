import KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly

/-! The genuine fixed tangent and fiber trivializations transform one
actual tensor into another chart. Continuity follows from the original
vector-bundle transition maps, with every covariant slot transformed by
the SAME inverse tangent transition. This is the local overlap input for
reconstructing one physical continuous curvature representative. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorTransition
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeFixedChartTensorAssembly

variable {n p : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

theorem nativeTrivializationTransition_apply
    (e e' : Trivialization F (π F V)) [e.IsLinear ℝ] [e'.IsLinear ℝ]
    (x : M) (hx : x ∈ e.baseSet ∩ e'.baseSet) (v : F) :
    e'.continuousLinearMapAt ℝ x (e.symmL ℝ x v) = e.coordChangeL ℝ e' x v := by
  rw [e'.continuousLinearMapAt_apply_of_mem ℝ hx.2,e.symmL_apply hx.1,
    e.coordChangeL_apply e' hx]

def nativeFixedChartTransitionTensor (a b : M)
    (c : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) F) (x : M) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) F :=
  ((trivializationAt F V a).coordChangeL ℝ (trivializationAt F V b) x).toContinuousLinearMap
    |>.compContinuousMultilinearMap
      ((c (extChartAt (𝓡 n) a x)).compContinuousLinearMap (fun _ =>
        ((trivializationAt (Model n) (TangentSpace (𝓡 n)) b).coordChangeL ℝ
          (trivializationAt (Model n) (TangentSpace (𝓡 n)) a) x).toContinuousLinearMap))

theorem nativeFixedChartTensorAssembly_transition (a b : M)
    (c : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) F)
    (x : M) (hx : x ∈ nativeTensorChartBase (n := n) F (V := V) a ∩ nativeTensorChartBase (n := n) F (V := V) b) :
    nativeFixedChartModelTensor F (V := V) b
      (nativeFixedChartTensorAssembly F (V := V) a c) x =
      nativeFixedChartTransitionTensor F (V := V) a b c x := by
  let ea := trivializationAt F V a
  let eb := trivializationAt F V b
  let ta := trivializationAt (Model n) (TangentSpace (𝓡 n)) a
  let tb := trivializationAt (Model n) (TangentSpace (𝓡 n)) b
  have hta := nativeTensorChartBase_tangent (n := n) F a x hx.1
  have htb := nativeTensorChartBase_tangent (n := n) F b x hx.2
  apply ContinuousMultilinearMap.ext
  intro v
  change eb.continuousLinearMapAt ℝ x (ea.symmL ℝ x
      (c (extChartAt (𝓡 n) a x)
        (fun j => ta.continuousLinearMapAt ℝ x (tb.symmL ℝ x (v j))))) =
    ea.coordChangeL ℝ eb x
      (c (extChartAt (𝓡 n) a x) (fun j => tb.coordChangeL ℝ ta x (v j)))
  rw [nativeTrivializationTransition_apply F ea eb x ⟨hx.1.2,hx.2.2⟩]
  have hslot (w : Model n) : ta.continuousLinearMapAt ℝ x (tb.symmL ℝ x w) =
      tb.coordChangeL ℝ ta x w := by
    rw [ta.continuousLinearMapAt_apply_of_mem ℝ hta,tb.symmL_apply htb,
      tb.coordChangeL_apply ta ⟨htb,hta⟩]
  simp only [hslot]

theorem nativeFixedChartTransitionTensor_continuousOn (a b : M)
    (c : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) F)
    (hc : ContinuousOn c (chartDomain F (V := V) a)) :
    ContinuousOn (nativeFixedChartTransitionTensor F (V := V) a b c)
      (nativeTensorChartBase (n := n) F (V := V) a ∩ nativeTensorChartBase (n := n) F (V := V) b) := by
  let U := nativeTensorChartBase (n := n) F (V := V) a ∩ nativeTensorChartBase (n := n) F (V := V) b
  let ea := trivializationAt F V a
  let eb := trivializationAt F V b
  let ta := trivializationAt (Model n) (TangentSpace (𝓡 n)) a
  let tb := trivializationAt (Model n) (TangentSpace (𝓡 n)) b
  let L (x : M) : Model n →L[ℝ] Model n := (tb.coordChangeL ℝ ta x).toContinuousLinearMap
  let R (x : M) : F →L[ℝ] F := (ea.coordChangeL ℝ eb x).toContinuousLinearMap
  have hL : ContinuousOn L U := by
    apply (continuousOn_coordChange ℝ tb ta).mono
    intro x hx
    exact ⟨nativeTensorChartBase_tangent (n := n) F b x hx.2,
      nativeTensorChartBase_tangent (n := n) F a x hx.1⟩
  have hR : ContinuousOn R U := by
    apply (continuousOn_coordChange ℝ ea eb).mono
    exact fun x hx => ⟨hx.1.2,hx.2.2⟩
  have hc' : ContinuousOn (fun x => c (extChartAt (𝓡 n) a x)) U :=
    hc.comp ((continuousOn_extChartAt a).mono (fun x hx => hx.1.1))
      (fun x hx => nativeTensorChartBase_chart_mem (n := n) F a x hx.1)
  have hslots : ContinuousOn (fun x => (fun _ : Fin p => L x)) U :=
    continuousOn_pi.mpr (fun _ => hL)
  have hinner : ContinuousOn (fun x =>
      (c (extChartAt (𝓡 n) a x)).compContinuousLinearMap (fun _ : Fin p => L x)) U := by
    have hcomp := (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
      ℝ (fun _ : Fin p => Model n) (fun _ : Fin p => Model n) F).cont
    exact (hcomp.comp_continuousOn hslots).clm_apply hc'
  exact ((ContinuousLinearMap.compContinuousMultilinearMapL
    ℝ (fun _ : Fin p => Model n) F F).continuous.comp_continuousOn hR).clm_apply hinner

theorem nativeFixedChartTensorAssembly_model_continuousOn (a b : M)
    (c : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) F)
    (hc : ContinuousOn c (chartDomain F (V := V) a)) :
    ContinuousOn (nativeFixedChartModelTensor F (V := V) b
      (nativeFixedChartTensorAssembly F (V := V) a c))
      (nativeTensorChartBase (n := n) F (V := V) a ∩ nativeTensorChartBase (n := n) F (V := V) b) := by
  apply (nativeFixedChartTransitionTensor_continuousOn F a b c hc).congr
  intro x hx
  exact nativeFixedChartTensorAssembly_transition F a b c x hx

#print axioms nativeFixedChartTensorAssembly_transition
#print axioms nativeFixedChartTransitionTensor_continuousOn
#print axioms nativeFixedChartTensorAssembly_model_continuousOn

end KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorTransition
