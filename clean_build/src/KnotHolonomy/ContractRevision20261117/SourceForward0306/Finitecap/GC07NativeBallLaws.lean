import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07NativeStrongBallBasis
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07IntrinsicGeodesic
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
def GeodesicBallLaws {m : ℕ} (G : FibreTensor (M := M) I) (U : Set M) : Prop :=
  (∀ x ∈ U, ∀ y ∈ U, ∃ c : ℝ → M, c 0 = x ∧ c 1 = y ∧ NativeGeo (m:=m) I G c ∧ MapsTo c (Icc 0 1) U) ∧
  (∀ a b : ℝ → M, NativeGeo (m:=m) I G a → NativeGeo (m:=m) I G b → a 0 = b 0 → a 1 = b 1 →
    MapsTo a (Icc 0 1) U → MapsTo b (Icc 0 1) U → EqOn a b (Icc 0 1))
theorem native_ball_laws (G : FibreTensor (M := M) I)
    (sm : ChartSmoothTensorOn I G univ) (sym : ∀ q u v, G q u v = G q v u)
    (pos : ∀ q v, v ≠ 0 → 0 < G q v v) (e : OrdinaryChart (M := M) I m)
    {K A O : Set V} {D : GC03Data (nativeChartMatrix I G e.chart) K A O} (B : GC05Data D)
    {p : V} {c w : ℝ} (H : StrongNormalBall B O p c w)
    (fit : pathBall (nativeChartMatrix I G e.chart) O p c ⊆ e.chart.target) :
    GeodesicBallLaws (m:=m) I G (e.chart.symm '' pathBall (nativeChartMatrix I G e.chart) O p c) := by
  let ball := pathBall (nativeChartMatrix I G e.chart) O p c
  let U := e.chart.symm '' ball
  have loc (x) (hx : x ∈ U) : x ∈ e.chart.source ∧ e.chart x ∈ ball := by
    obtain ⟨z,hz,rfl⟩ := hx
    exact ⟨e.chart.map_target (fit hz),by rwa [e.chart.right_inv (fit hz)]⟩
  constructor
  · intro x hx y hy
    have h := H.connects _ (loc x hx).2 _ (loc y hy).2
    let Y := normalPath B (e.chart x,e.chart y)
    refine ⟨fun t => e.chart.symm (Y t).1,?_,?_,?_,?_⟩
    · exact (congrArg e.chart.symm h.2.1).trans (e.chart.left_inv (loc x hx).1)
    · exact (congrArg e.chart.symm h.2.2.1).trans (e.chart.left_inv (loc y hy).1)
    · exact geo_of_local_lift I G sm sym pos e Y (fun t ht => ⟨fit ((h.2.2.2 t ht).1),(h.2.2.2 t ht).2⟩)
    · intro t ht
      exact ⟨(Y t).1,(h.2.2.2 t ht).1,rfl⟩
  · intro a b ag bg h0 h1 am bm
    obtain ⟨Y,hY⟩ := ag e (fun t ht => (loc _ (am ht)).1)
    obtain ⟨Z,hZ⟩ := bg e (fun t ht => (loc _ (bm ht)).1)
    have u := H.unique Y (fun t ht => ⟨(hY t ht).1.symm ▸ (loc _ (am ht)).2,(hY t ht).2⟩)
    have v := H.unique Z (fun t ht => ⟨(hZ t ht).1.symm ▸ (loc _ (bm ht)).2,(hZ t ht).2⟩)
    have end0 : (Y 0).1 = (Z 0).1 := (hY 0 (by norm_num)).1.trans ((congrArg e.chart h0).trans (hZ 0 (by norm_num)).1.symm)
    have end1 : (Y 1).1 = (Z 1).1 := (hY 1 (by norm_num)).1.trans ((congrArg e.chart h1).trans (hZ 1 (by norm_num)).1.symm)
    rw [end0,end1] at u
    intro t ht
    have same := congrArg Prod.fst ((u ht).trans (v ht).symm)
    exact e.chart.injOn (loc _ (am ht)).1 (loc _ (bm ht)).1 ((hY t ht).1.symm.trans (same.trans (hZ t ht).1))
#print axioms native_ball_laws
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
