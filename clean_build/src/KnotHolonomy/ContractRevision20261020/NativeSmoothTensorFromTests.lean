import KnotHolonomy.ContractRevision20261020.NativeFixedChartFields
import KnotHolonomy.ContractRevision20261020.NativeGlobalBundleConstants

/-! Genuine global smooth contractions characterize the literal original
SmoothTensor condition. A common smooth bump supplies fixed-chart fields
near any point of the fixed chart, including points other than its center.
All coordinate identifications are restricted to the actual chart target. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

/-- The chart owner and the localization point can be different. One
genuine bump preserves the entire original fixed-chart tangent frame on
one common neighborhood of the specified point. -/
theorem exists_globalFixedChartFieldsAt (q x : M)
    (hx : x ∈ (extChartAt (𝓡 n) q).source) :
    ∃ X : Fin n → VectorField (n := n) (M := M),
      (∀ i, ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,Model n)) ∞
        (fun y => (⟨y,X i y⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n))))) ∧
      ∀ᶠ y in 𝓝 x, ∀ i, X i y = nativeFixedChartField q i y := by
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) q
  have hxb : x ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
  obtain ⟨ψ, _, hψ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) x).mem_iff.mp
      (e.open_baseSet.mem_nhds hxb)
  refine ⟨fun i => (ψ : M → ℝ) • nativeFixedChartField q i, ?_, ?_⟩
  · intro i
    exact ψ.contMDiff.contMDiffOn.smul_section_of_tsupport e.open_baseSet hψ
      (nativeFixedChartField_contMDiffOn q i)
  · filter_upwards [ψ.eventuallyEq_one] with y hy
    intro i
    simp only [Pi.smul_apply', hy, Pi.one_apply, one_smul]

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)]

/-- Smoothness against genuine global smooth vector fields implies
smoothness of every literal original fixed-chart coefficient. The same
tensor is evaluated throughout; no replacement tensor is reconstructed. -/
theorem nativeSmoothTensor_of_smoothGlobalContractions {p : ℕ}
    (a : Tensor (n := n) (V := V) p)
    (h : ∀ X : Fin p → VectorField (n := n) (M := M),
      (∀ i, ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,Model n)) ∞
        (fun x => (⟨x,X i x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n))))) →
      ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,F)) ∞
        (fun x => (⟨x,a x (fun i => X i x)⟩ : TotalSpace F V))) :
    SmoothTensor F a := by
  intro q index z hz
  let x := (extChartAt (𝓡 n) q).symm z
  let e := trivializationAt F V q
  obtain ⟨X,hX,hXloc⟩ := exists_globalFixedChartFieldsAt q x
    ((extChartAt (𝓡 n) q).map_target hz.1)
  have hs := h (fun j => X (index j)) (fun j => hX (index j))
  have hc : ContMDiffAt (𝓡 n) 𝓘(ℝ,F) ∞
      (fun y => (e ⟨y,a y (fun j => X (index j) y)⟩).2) x :=
    (e.contMDiffAt_section_iff hz.2).mp (hs x)
  have hi := (contMDiffWithinAt_extChartAt_symm_target
    (I := 𝓡 n) (n := ∞) q hz.1).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hz.1)
  have hcomposed := (hc.comp z hi).contDiffAt
  apply ContDiffAt.contDiffWithinAt
  apply hcomposed.congr_of_eventuallyEq
  filter_upwards [hi.continuousAt.tendsto.eventually hXloc,
    (isOpen_extChartAt_target q).mem_nhds hz.1] with w hwX hw
  exact congrArg (fun v : Fin p → TangentSpace (𝓡 n) ((extChartAt (𝓡 n) q).symm w) =>
      (e ⟨(extChartAt (𝓡 n) q).symm w,a ((extChartAt (𝓡 n) q).symm w) v⟩).2)
    (funext (fun j => ((hwX (index j)).trans
      (nativeFixedChartField_on_chart q w hw (index j))).symm))

/-- Both directions concern the same original tensor and actual charts. -/
theorem nativeSmoothTensor_iff_smoothGlobalContractions {p : ℕ}
    (a : Tensor (n := n) (V := V) p) :
    SmoothTensor F a ↔
      ∀ X : Fin p → VectorField (n := n) (M := M),
        (∀ i, ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,Model n)) ∞
          (fun x => (⟨x,X i x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n))))) →
        ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,F)) ∞
          (fun x => (⟨x,a x (fun i => X i x)⟩ : TotalSpace F V)) := by
  constructor
  · intro ha X hX q
    exact smoothTensor_contraction_contMDiffAt F a ha q X (fun i => hX i q)
  · exact nativeSmoothTensor_of_smoothGlobalContractions F a

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
