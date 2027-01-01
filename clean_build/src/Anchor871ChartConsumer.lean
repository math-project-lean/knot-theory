import Anchor871GlobalOpen
noncomputable section
set_option autoImplicit false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GG01 GG25Canonical
set_option allowUnsafeReducibility true in
attribute [local reducible] punctBox axisPlane axisBox fullDisk

/-- Registered inverse data supplies the off-axis anchors; the chart assumptions
below are only a separately exposed topological intermediate, not SOURCE smoothness. -/
theorem registered871_chart_global_regular
    {M N X : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace X]
    {a : axisPlane} {r δ : ℝ} {hd : δ≤r} {U W : Set M}
    {E : punctBox (a:=a) (R:=r) ≃ₜ U} {F : punctBox (a:=a) (R:=δ) ≃ₜ W}
    {L : axisBox a δ → M} {K : M → N} {div : Set N}
    (inv : Original829InverseData hd U W E F L K div)
    (emb : IsOpenEmbedding (K ∘ L))
    (j : X→N) (V : Set X) (hV : IsOpen V) (hj : ContinuousOn j V)
    (hmap : MapsTo j V (range (K ∘ L)))
    (hop : ∀ A : Set X,IsOpen A → IsOpen (j '' (V∩A))) :
    let R := (V∩j ⁻¹' (range (K ∘ L) \ div)) ∪ (closure V)ᶜ
    IsOpen R ∧ Dense R ∧ ∀x∈V∩R,j x∉div := by
  dsimp only
  have h := registered871_regular_open_dense inv emb
  have hc := chart871_regular_pullback j (range (K ∘ L)) (range (K ∘ L) \ div)
    V hV h.1 hj hmap h.2 hop
  have he := global871_regular_extension V (V∩j ⁻¹' (range (K ∘ L) \ div)) hc.1 hc.2
  refine ⟨he.1,he.2.1,?_⟩
  intro x hx
  exact (he.2.2 x hx.1 hx.2).2.2
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
