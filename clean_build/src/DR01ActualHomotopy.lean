import OriginalGC12NormalConnector1106

noncomputable section
set_option autoImplicit false

open Set Filter Function Manifold Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

open GC02 GC03 GC04 GC05 GC06 GC07 GC12

universe u

section OriginalNormalFamily

variable {E H M : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)
  [IsManifold I ∞ M] [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
variable {m : ℕ} (G : FibreTensor (M := M) I)
  (e : OrdinaryChart (M := M) I m)

local notation "V" => Coord m
local notation "g" => nativeChartMatrix I G e.chart

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] in
/-- The exact GC12 normal connector has a full joint smooth germ in the
moving endpoint and time, including both endpoints of the time interval.
The original normal data and its original radius are retained. -/
theorem originalNormalArc_joint_contMDiffAt
    {K O : Set V} {D₀ : GC03Data g K O O}
    (A₀ : GC04Data D₀) (B₀ : GC05Data D₀)
    {z₀ : V} {r w : ℝ} (h₀ : StrongNormalBall B₀ O z₀ r w)
    (fit : pathBall g O z₀ r ⊆ e.chart.target)
    {x b : M}
    (hx : x ∈ e.chart.symm '' pathBall g O z₀ r)
    (hb : b ∈ e.chart.symm '' pathBall g O z₀ r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ, ℝ) I) I ∞
      (fun q : ℝ × M => originalNormalArc1106 I G e B₀ q.2 b q.1) (t, x) := by
  let c := e.chart
  let A := pathBall g O z₀ r
  have loc (y : M) (hy : y ∈ c.symm '' A) :
      y ∈ c.source ∧ c y ∈ A := by
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨c.map_target (fit hz), by rwa [c.right_inv (fit hz)]⟩
  have p := h₀.connects _ (loc x hx).2 _ (loc b hb).2
  have normal := normalPath_laws A₀ B₀ _ p.1
  let Z : ℝ × M → V × ℝ := fun q => (c q.2, q.1)
  let N : V × ℝ → V := fun z => (normalPath B₀ (z.1, c b) z.2).1
  have hinsert : ContDiff ℝ ∞ (fun z : V × ℝ => ((z.1, c b), z.2)) := by
    fun_prop
  have hN : ContDiffAt ℝ ∞ N (Z (t, x)) :=
    ((normal.2.2 t ht).2.2).fst.comp
      (f := fun z : V × ℝ => ((z.1, c b), z.2)) (Z (t, x)) hinsert.contDiffAt
  have hc : ContMDiffAt I 𝓘(ℝ, V) ∞ c x :=
    (e.smooth x (loc x hx).1).contMDiffAt
      (c.open_source.mem_nhds (loc x hx).1)
  have hZ : ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ, ℝ) I)
      𝓘(ℝ, V × ℝ) ∞ Z (t, x) := by
    have hsnd : ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ, ℝ) I) I ∞
        (fun q : ℝ × M => q.2) (t, x) := contMDiff_snd.contMDiffAt
    have hfst : ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ, ℝ) I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => q.1) (t, x) := contMDiff_fst.contMDiffAt
    have hp := (hc.comp (t, x) hsnd).prodMk hfst
    rw [← modelWithCornersSelf_prod] at hp
    rw [chartedSpaceSelf_prod] at hp
    exact hp
  have hN' : ContMDiffAt 𝓘(ℝ, V × ℝ) 𝓘(ℝ, V) ∞ N
      (Z (t, x)) := contMDiffAt_iff_contDiffAt.mpr hN
  have hnz := hN'.comp (t, x) hZ
  have target : N (Z (t, x)) ∈ c.target :=
    fit (p.2.2.2 t ht).1
  have hinv : ContMDiffAt 𝓘(ℝ, V) I ∞ c.symm (N (Z (t, x))) :=
    (e.inverse _ target).contMDiffAt (c.open_target.mem_nhds target)
  exact hinv.comp (t, x) hnz

/-- On the actual metric chart used by GC12, the auxiliary GC04 datum is
constructed from that same GC03 datum. Joint smoothness is an output. -/
theorem originalNormalArc_joint_contMDiffAt_of_metric
    (sm : ChartSmoothTensorOn I G univ)
    (sym : ∀ q u v, G q u v = G q v u)
    (pos : ∀ q v, v ≠ 0 → 0 < G q v v)
    {z₀ : V} {D₀ : GC03Data g {z₀} e.chart.target e.chart.target}
    (B₀ : GC05Data D₀) {r w : ℝ}
    (h₀ : StrongNormalBall B₀ e.chart.target z₀ r w)
    (fit : pathBall g e.chart.target z₀ r ⊆ e.chart.target)
    {x b : M}
    (hx : x ∈ e.chart.symm '' pathBall g e.chart.target z₀ r)
    (hb : b ∈ e.chart.symm '' pathBall g e.chart.target z₀ r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ, ℝ) I) I ∞
      (fun q : ℝ × M => originalNormalArc1106 I G e B₀ q.2 b q.1) (t, x) := by
  have src : ({z₀} : Set V) ⊆ e.chart.target :=
    singleton_subset_iff.mpr (fit h₀.center)
  let A₀ := buildGC04 D₀ src e.chart.open_target Subset.rfl
    (native_matrix_smooth I G sm e.chart e.inverse)
    (fun q hq =>
      (native_matrix_positive I G sym pos e.chart e.inverse e.smooth q hq).det_pos.ne')
  exact originalNormalArc_joint_contMDiffAt I G e A₀ B₀ h₀ fit hx hb ht

end OriginalNormalFamily

#print axioms originalNormalArc_joint_contMDiffAt
#print axioms originalNormalArc_joint_contMDiffAt_of_metric

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
