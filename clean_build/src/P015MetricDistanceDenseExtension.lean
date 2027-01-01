import P015LocalMetricPathTransport
import Mathlib.Topology.Sequences

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Filter Manifold
open scoped ContDiff Topology Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41MetricTransport
open GG02

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
  [LocallyCompactSpace M] [T2Space M] [SigmaCompactSpace M] [FirstCountableTopology M]
  (G : ∀ q : M, TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)

/-- A continuous actual map preserving intrinsic distances on a dense regular
set preserves them also at every filled-axis endpoint. The original 819/820
finite-path distance extension is applied without replacing the metric. -/
theorem ambientIntrinsic_dense_extension
    (hpos : ∀ q, ∀ v : TangentSpace I q, v≠0 → 0<G q v v)
    (hcont : Continuous (fun z : TangentBundle I M => G z.proj z.2 z.2))
    (U : Set M) (hU : IsOpen U) (R : Set M) (hR : Dense R)
    (f : M → M) (hf : ContinuousOn f U)
    (hregular : ∀ a ∈ U, a∈R → ∀ b ∈ U, b∈R →
      ambientIntrinsic I G univ (f a) (f b) = ambientIntrinsic I G univ a b) :
    ∀ a ∈ U, ∀ b ∈ U,
      ambientIntrinsic I G univ (f a) (f b) = ambientIntrinsic I G univ a b := by
  let D : U → U → ENNReal := fun a b => ambientIntrinsic I G univ (f a.val) (f b.val)
  let T : U → U → ENNReal := fun a b => ambientIntrinsic I G univ a.val b.val
  let A := {a : U | a.val∈R}
  let j : A → U := Subtype.val
  have hd : Dense A := hR.preimage hU.isOpenMap_subtype_val
  have happ : ∀ a : U, ∃ u : ℕ → A,
      Tendsto (fun i => D a (j (u i))) atTop (𝓝 0) ∧
      Tendsto (fun i => T a (j (u i))) atTop (𝓝 0) := by
    intro a
    obtain ⟨u,hu,htu⟩ := mem_closure_iff_seq_limit.mp (hd a)
    refine ⟨fun i => ⟨u i,hu i⟩,?_,?_⟩
    · have hur : Tendsto (fun i => (u i).val) atTop (𝓝 a.val) :=
        continuous_subtype_val.continuousAt.tendsto.comp htu
      have huf : Tendsto (fun i => f (u i).val) atTop (𝓝 (f a.val)) :=
        ((hf a.val a.property).continuousAt (hU.mem_nhds a.property)).tendsto.comp hur
      exact relative819_tendsto_zero I G hpos hcont univ isOpen_univ (f a.val) (mem_univ _)
        atTop (fun _ => f a.val) (fun i => f (u i).val) tendsto_const_nhds huf
    · have hur : Tendsto (fun i => (u i).val) atTop (𝓝 a.val) :=
        continuous_subtype_val.continuousAt.tendsto.comp htu
      exact relative819_tendsto_zero I G hpos hcont univ isOpen_univ a.val (mem_univ _)
        atTop (fun _ => a.val) (fun i => (u i).val) tendsto_const_nhds hur
  have heq : ∀ a b : U, D a b=T a b :=
    relative820_all_endpoints j D T
      (fun a b => ambientIntrinsic_symm I G univ (f a.val) (f b.val))
      (fun a b => ambientIntrinsic_symm I G univ a.val b.val)
      (fun a b c => ambientIntrinsic_triangle I G univ (f a.val) (f b.val) (f c.val))
      (fun a b c => ambientIntrinsic_triangle I G univ a.val b.val c.val)
      happ
      (fun a b => hregular a.val.val a.val.property a.property b.val.val b.val.property b.property)
  intro a ha b hb
  exact heq ⟨a,ha⟩ ⟨b,hb⟩

#print axioms ambientIntrinsic_dense_extension

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41MetricTransport
