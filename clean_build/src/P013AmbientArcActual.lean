import P013AmbientArcOpen

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Manifold Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
open GC02 GC03 GC04 GC05 GC06 GC07
universe u
variable {E H M : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)
  [IsManifold I ∞ M] [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
variable {m : ℕ} (G : FibreTensor (M:=M) I) (e : OrdinaryChart (M:=M) I m)
local notation "V" => Coord m
local notation "g" => nativeChartMatrix I G e.chart
local notation "It" => 𝓘(ℝ,ℝ)

/-- A single genuine open domain contains the whole original ball times [0,1].
The endpoint and original normal-arc formula are unchanged.  GC04 is derived
from the retained metric, rather than added as a new caller assumption. -/
theorem originalNormalArc1106_sameMetric_openPrism
    (sm : ChartSmoothTensorOn I G univ)
    (sym : ∀ q u v, G q u v = G q v u)
    (pos : ∀ q v, v ≠ 0 → 0 < G q v v)
    {z₀ : V} {D : GC03Data g {z₀} e.chart.target e.chart.target} (B : GC05Data D)
    {r w : ℝ} (h₀ : StrongNormalBall B e.chart.target z₀ r w)
    (fit : pathBall g e.chart.target z₀ r ⊆ e.chart.target)
    (b : M) (hb : b ∈ e.chart.symm '' pathBall g e.chart.target z₀ r) :
    ∃ U : Set (M × ℝ), IsOpen U ∧
      (∀ x ∈ e.chart.symm '' pathBall g e.chart.target z₀ r,
        ∀ t ∈ Icc (0:ℝ) 1, (x,t) ∈ U) ∧
      ContMDiffOn (I.prod It) I ∞
        (fun q : M × ℝ => originalNormalArc1106 I G e B q.1 b q.2) U := by
  have hsrc : ({z₀} : Set V) ⊆ e.chart.target := singleton_subset_iff.mpr (fit h₀.center)
  let A := buildGC04 D hsrc e.chart.open_target Subset.rfl
    (native_matrix_smooth I G sm e.chart e.inverse)
    (fun q hq => (native_matrix_positive I G sym pos e.chart e.inverse e.smooth q hq).det_pos.ne')
  have loc (y : M) (hy : y ∈ e.chart.symm '' pathBall g e.chart.target z₀ r) :
      y ∈ e.chart.source ∧ e.chart y ∈ pathBall g e.chart.target z₀ r := by
    obtain ⟨z,hz,rfl⟩ := hy
    exact ⟨e.chart.map_target (fit hz),by rwa [e.chart.right_inv (fit hz)]⟩
  have hb' := loc b hb
  let J : M × ℝ → (M × M) × ℝ := fun q => ((q.1,b),q.2)
  let U := J ⁻¹' originalNormalArc1106_openDomain I G e B
  have hJ : ContMDiff (I.prod It) ((I.prod I).prod It) ∞ J :=
    (contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd
  refine ⟨U,(originalNormalArc1106_openDomain_isOpen I G e B).preimage hJ.continuous,?_,?_⟩
  · intro x hx t ht
    have hx' := loc x hx
    exact ⟨hx'.1,hb'.1,(h₀.connects _ hx'.2 _ hb'.2).1,by constructor <;> linarith [ht.1,ht.2]⟩
  · intro q hq
    exact ((originalNormalArc1106_jointSmoothAt_openTime I G e A B Subset.rfl (J q) hq).comp q
      hJ.contMDiffAt).contMDiffWithinAt

#print axioms originalNormalArc1106_sameMetric_openPrism
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
