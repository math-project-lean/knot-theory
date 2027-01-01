import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07NativeBallLaws
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Bundle Manifold Matrix
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
open GC02 GC03 GC04
variable {m : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
local notation "V" => Coord m
local notation "Iv" => 𝓘(ℝ,V)
open GC05 GC06
variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
def IsNativeBallAt (G : FibreTensor (M := M) I) (e : OrdinaryChart (M := M) I m) (p : M) (S : Set M) : Prop :=
  let g := nativeChartMatrix I G e.chart
  ∃ (D : GC03Data g {e.chart p} e.chart.target e.chart.target) (B : GC05Data D) (r w : ℝ),
    0 < r ∧ 0 < w ∧ StrongNormalBall B e.chart.target (e.chart p) r w ∧
    pathBall g e.chart.target (e.chart p) r ⊆ e.chart.target ∧
    S = e.chart.symm '' pathBall g e.chart.target (e.chart p) r
theorem actual_native_ball_at (G : FibreTensor (M := M) I)
    (sm : ChartSmoothTensorOn I G univ) (sym : ∀ q u v, G q u v = G q v u)
    (pos : ∀ q v, v ≠ 0 → 0 < G q v v) (e : OrdinaryChart (M := M) I m)
    (p : M) (hp : p ∈ e.chart.source) (U : Set M) (hU : IsOpen U) (pU : p ∈ U) :
    ∃ S : Set M, IsNativeBallAt I G e p S ∧ IsOpen S ∧ p ∈ S ∧ closure S ⊆ U ∧ GeodesicBallLaws (m:=m) I G S := by
  obtain ⟨D,B,c,w,hc,hw,H,fit,pm,op,cl⟩ :=
    native_strong_ball_inneighborhood I G sm sym pos e.chart e.smooth e.inverse p hp U hU pU
  exact ⟨_,⟨D,B,c,w,hc,hw,H,fit,rfl⟩,op,pm,cl,native_ball_laws I G sm sym pos e B H fit⟩
#print axioms actual_native_ball_at
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
