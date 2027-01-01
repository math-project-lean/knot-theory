import AD04Original1106JointSmoothConnector
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Manifold Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03 GC04 GC05

/-- The original time rescaling has genuine open margin on both sides of [0,1]. -/
theorem normalPath_coordinateSmooth_openTime
    {m : ℕ} {g : MetricCoeff m} {K I O : Set (Coord m)}
    {D : GC03Data g K I O} (A : GC04Data D) (B : GC05Data D)
    (z : Phase m) (hz : z ∈ B.chart.target) (t : ℝ) (ht : t ∈ Ioo (-2:ℝ) 2) :
    ContDiffAt ℝ ∞ (fun q : Phase m × ℝ => (normalPath B q.1 q.2).1) (z,t) := by
  let b := D.time / 2
  have hb : 0 < b := half_pos D.time_pos
  have htime : b * t ∈ Ioo (-D.time) D.time := by
    have hlo := mul_lt_mul_of_pos_left ht.1 hb
    have hhi := mul_lt_mul_of_pos_left ht.2 hb
    dsimp [b] at hlo hhi ⊢
    constructor <;> nlinarith
  let v := B.chart.symm z
  let w := (v.1,b⁻¹ • v.2)
  have tw : w ∈ Metric.thickening D.radius (phaseZero K) :=
    (B.tube_bound (B.chart.symm z) (B.chart.map_target hz)).2
  have log := ((B.smooth_inverse z hz).contDiffAt (B.chart.open_target.mem_nhds hz)).comp
    (z,t) (contDiffAt_fst : ContDiffAt ℝ ∞ (Prod.fst : Phase m × ℝ → Phase m) (z,t))
  let F : Phase m × ℝ → Phase m × ℝ :=
    fun q => (((B.chart.symm q.1).1,b⁻¹ • (B.chart.symm q.1).2),b * q.2)
  have hc : ContDiffAt ℝ ∞ F (z,t) :=
    by
      dsimp only [F]
      exact (log.fst.prodMk ((contDiffAt_const (c := b⁻¹)).smul log.snd)).prodMk
        ((contDiffAt_const (c := b)).mul contDiffAt_snd)
  have hdom : (w,b*t) ∈ Metric.thickening D.radius (phaseZero K) ×ˢ Ioo (-D.time) D.time :=
    ⟨tw,htime⟩
  have hopen : IsOpen (Metric.thickening D.radius (phaseZero K) ×ˢ Ioo (-D.time) D.time) :=
    Metric.isOpen_thickening.prod isOpen_Ioo
  have hf : ContDiffAt ℝ ∞ (fun q : Phase m × ℝ => D.flow q.1 q.2) (w,b*t) :=
    (A.joint_smooth (w,b*t) hdom).contDiffAt (hopen.mem_nhds hdom)
  have hf' : ContDiffAt ℝ ∞ (fun q : Phase m × ℝ => D.flow q.1 q.2) (F (z,t)) := hf
  have hcomp := hf'.comp (z,t) hc
  have hout := hcomp.fst
  simpa only [normalPath, reparam, b, F, Function.comp_def] using hout

theorem normalPath_chart_bound_openTime
    {m : ℕ} {g : MetricCoeff m} {K I O : Set (Coord m)}
    {D : GC03Data g K I O} (B : GC05Data D)
    (z : Phase m) (hz : z ∈ B.chart.target) (t : ℝ) (ht : t ∈ Ioo (-2:ℝ) 2) :
    (normalPath B z t).1 ∈ I := by
  have hb : 0 < D.time / 2 := half_pos D.time_pos
  have hlo := mul_lt_mul_of_pos_left ht.1 hb
  have hhi := mul_lt_mul_of_pos_left ht.2 hb
  have ht' : D.time / 2 * t ∈ Icc (-D.time) D.time := by
    constructor <;> nlinarith
  exact D.chart_bound _ (B.tube_bound _ (B.chart.map_target hz)).2 _ ht'

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
open GC02 GC03 GC04 GC05 GC06 GC07
universe u
variable {E H M : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)
variable {m : ℕ} (G : FibreTensor (M:=M) I) (e : OrdinaryChart (M:=M) I m)
local notation "V" => Coord m
local notation "g" => nativeChartMatrix I G e.chart
local notation "Iv" => 𝓘(ℝ,V)
local notation "It" => 𝓘(ℝ,ℝ)

/-- The original arc, jointly in both endpoints and time, on its actual open domain. -/
def originalNormalArc1106_openDomain
    {K O : Set V} {D : GC03Data g K O O} (B : GC05Data D) : Set ((M × M) × ℝ) :=
  {q | q.1.1 ∈ e.chart.source ∧ q.1.2 ∈ e.chart.source ∧
    (e.chart q.1.1,e.chart q.1.2) ∈ B.chart.target ∧ q.2 ∈ Ioo (-2:ℝ) 2}

private theorem originalNormalArc1106_endpointCoordinates_smoothAt
    (q : (M × M) × ℝ) (hx : q.1.1 ∈ e.chart.source) (hb : q.1.2 ∈ e.chart.source) :
    ContMDiffAt ((I.prod I).prod It) 𝓘(ℝ,Phase m) ∞
      (fun r : (M × M) × ℝ => (e.chart r.1.1,e.chart r.1.2)) q := by
  have hfx : ContMDiffAt ((I.prod I).prod It) I ∞ (fun r : (M × M) × ℝ => r.1.1) q :=
    contMDiffAt_fst.comp q contMDiffAt_fst
  have hfb : ContMDiffAt ((I.prod I).prod It) I ∞ (fun r : (M × M) × ℝ => r.1.2) q :=
    contMDiffAt_snd.comp q contMDiffAt_fst
  have hcx := e.smooth.contMDiffAt (e.chart.open_source.mem_nhds hx)
  have hcb := e.smooth.contMDiffAt (e.chart.open_source.mem_nhds hb)
  exact (hcx.comp q hfx).prodMk_space (hcb.comp q hfb)

theorem originalNormalArc1106_openDomain_isOpen
    {K O : Set V} {D : GC03Data g K O O} (B : GC05Data D) :
    IsOpen (originalNormalArc1106_openDomain I G e B) := by
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  obtain ⟨hx,hb,hz,ht⟩ := hq
  have h₁ : {r : (M × M) × ℝ | r.1.1 ∈ e.chart.source} ∈ 𝓝 q :=
    (continuous_fst.comp continuous_fst).continuousAt.preimage_mem_nhds
      (e.chart.open_source.mem_nhds hx)
  have h₂ : {r : (M × M) × ℝ | r.1.2 ∈ e.chart.source} ∈ 𝓝 q :=
    (continuous_snd.comp continuous_fst).continuousAt.preimage_mem_nhds
      (e.chart.open_source.mem_nhds hb)
  have h₃ : {r : (M × M) × ℝ | (e.chart r.1.1,e.chart r.1.2) ∈ B.chart.target} ∈ 𝓝 q :=
    (originalNormalArc1106_endpointCoordinates_smoothAt I e q hx hb).continuousAt.preimage_mem_nhds
      (B.chart.open_target.mem_nhds hz)
  have h₄ : {r : (M × M) × ℝ | r.2 ∈ Ioo (-2:ℝ) 2} ∈ 𝓝 q :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht)
  filter_upwards [h₁,h₂,h₃,h₄] with r h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem originalNormalArc1106_jointSmoothAt_openTime
    {K O : Set V} {D : GC03Data g K O O} (A : GC04Data D) (B : GC05Data D)
    (inside : O ⊆ e.chart.target)
    (q : (M × M) × ℝ) (hq : q ∈ originalNormalArc1106_openDomain I G e B) :
    ContMDiffAt ((I.prod I).prod It) I ∞
      (fun r : (M × M) × ℝ => originalNormalArc1106 I G e B r.1.1 r.1.2 r.2) q := by
  obtain ⟨hx,hb,hz,ht⟩ := hq
  let Z : (M × M) × ℝ → Phase m × ℝ :=
    fun r => ((e.chart r.1.1,e.chart r.1.2),r.2)
  have hZ : ContMDiffAt ((I.prod I).prod It) 𝓘(ℝ,Phase m × ℝ) ∞ Z q :=
    (originalNormalArc1106_endpointCoordinates_smoothAt I e q hx hb).prodMk_space contMDiffAt_snd
  let N : Phase m × ℝ → V := fun p => (normalPath B p.1 p.2).1
  have hN : ContDiffAt ℝ ∞ N (Z q) :=
    normalPath_coordinateSmooth_openTime A B _ hz _ ht
  have hNZ : ContMDiffAt ((I.prod I).prod It) Iv ∞ (N ∘ Z) q := hN.comp_contMDiffAt hZ
  have htarget : N (Z q) ∈ e.chart.target := inside (normalPath_chart_bound_openTime B _ hz _ ht)
  have hinv : ContMDiffAt Iv I ∞ (e.chart.symm : V → M) (N (Z q)) :=
    e.inverse.contMDiffAt (e.chart.open_target.mem_nhds htarget)
  exact hinv.comp q hNZ

theorem originalNormalArc1106_jointSmoothOn_openDomain
    {K O : Set V} {D : GC03Data g K O O} (A : GC04Data D) (B : GC05Data D)
    (inside : O ⊆ e.chart.target) :
    ContMDiffOn ((I.prod I).prod It) I ∞
      (fun r : (M × M) × ℝ => originalNormalArc1106 I G e B r.1.1 r.1.2 r.2)
      (originalNormalArc1106_openDomain I G e B) := by
  intro q hq
  exact (originalNormalArc1106_jointSmoothAt_openTime I G e A B inside q hq).contMDiffWithinAt

/-- Fixing the same endpoint preserves the explicit open smooth neighborhood. -/
theorem originalNormalArc1106_fixedEndpoint_openNeighborhood
    {K O : Set V} {D : GC03Data g K O O} (A : GC04Data D) (B : GC05Data D)
    (inside : O ⊆ e.chart.target)
    (x b : M) (hx : x ∈ e.chart.source) (hb : b ∈ e.chart.source)
    (hz : (e.chart x,e.chart b) ∈ B.chart.target) (t : ℝ) (ht : t ∈ Ioo (-2:ℝ) 2) :
    ∃ U : Set (M × ℝ), IsOpen U ∧ (x,t) ∈ U ∧
      ContMDiffOn (I.prod It) I ∞
        (fun q : M × ℝ => originalNormalArc1106 I G e B q.1 b q.2) U := by
  let J : M × ℝ → (M × M) × ℝ := fun q => ((q.1,b),q.2)
  let U := J ⁻¹' originalNormalArc1106_openDomain I G e B
  have hJ : ContMDiff (I.prod It) ((I.prod I).prod It) ∞ J :=
    (contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd
  refine ⟨U,(originalNormalArc1106_openDomain_isOpen I G e B).preimage hJ.continuous,
    ⟨hx,hb,hz,ht⟩,?_⟩
  intro q hq
  exact ((originalNormalArc1106_jointSmoothAt_openTime I G e A B inside (J q) hq).comp q
    hJ.contMDiffAt).contMDiffWithinAt

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
