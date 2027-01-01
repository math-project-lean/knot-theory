import I07SameAtlasConnectionDependence

/-! Germ invariance of the complete covariant contraction and its weighted
conjugation. Every connection term and weight derivative is retained. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07NativeContractionGerm
open NativeFiniteJets I07NativeCovariantCoefficients I07SameAtlasConnectionDependence
universe u v
variable {M : Type u} [TopologicalSpace M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (C : LocalConnectionCoefficients A V)
  (g : NativeMetricData A) (i : A.Chart)

theorem nativeContraction_congr_germ
    {u v : A.Model → RawTarget A.dimension (V i)} {x : A.Model}
    (h : u =ᶠ[𝓝 x] v) :
    nativeContraction B C g i u x = nativeContraction B C g i v x := by
  have hs : (fun y => scalarTensor (u y)) =ᶠ[𝓝 x] (fun y => scalarTensor (v y)) :=
    h.mono (fun _ hy => congrArg scalarTensor hy)
  have hF : (fun y => formTensor (u y)) =ᶠ[𝓝 x] (fun y => formTensor (v y)) :=
    h.mono (fun _ hy => congrArg formTensor hy)
  unfold nativeContraction
  rw [covariantTensor_congr_germ C i hs, covariantTensor_congr_germ C i hF]

theorem nativeContraction_congr_on_open
    {u v : A.Model → RawTarget A.dimension (V i)} {W : Set A.Model}
    (hW : IsOpen W) {x : A.Model} (hx : x ∈ W) (h : Set.EqOn u v W) :
    nativeContraction B C g i u x = nativeContraction B C g i v x :=
  nativeContraction_congr_germ B C g i (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨W, hW.mem_nhds hx, h⟩)

theorem weightedContraction_congr_germ
    {w w' : A.Model → ℝ} {u v : A.Model → RawTarget A.dimension (V i)}
    {x : A.Model} (hw : w =ᶠ[𝓝 x] w') (hu : u =ᶠ[𝓝 x] v) :
    w x • nativeContraction B C g i (fun y => (w y)⁻¹ • u y) x =
      w' x • nativeContraction B C g i (fun y => (w' y)⁻¹ • v y) x := by
  have h : (fun y => (w y)⁻¹ • u y) =ᶠ[𝓝 x] (fun y => (w' y)⁻¹ • v y) :=
    (hw.and hu).mono (fun _ hy => by
      dsimp only
      rw [hy.1, hy.2])
  rw [hw.self_of_nhds, nativeContraction_congr_germ B C g i h]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07NativeContractionGerm

open KnotHolonomy.ContractRevision20261117.SourceForward0306.I07NativeContractionGerm
#print axioms nativeContraction_congr_germ
#print axioms weightedContraction_congr_germ
