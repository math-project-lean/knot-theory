import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07NativeBallWitness
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07TopologicalStarWindows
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
theorem finite_global_native_cover (G : FibreTensor (M := M) I)
    (sm : ChartSmoothTensorOn I G univ) (sym : ∀ q u v, G q u v = G q v u)
    (pos : ∀ q v, v ≠ 0 → 0 < G q v v) (F : Set M) (hF : IsCompact F)
    (e : F → OrdinaryChart (M := M) I m) (hc : ∀ p : F, p.val ∈ (e p).chart.source)
    (L : F → Set M) (lo : ∀ p, IsOpen (L p)) (lp : ∀ p : F, p.val ∈ L p) :
    ∃ S : F → Set M, ∃ a : Finset F,
      (∀ p, IsNativeBallAt I G (e p) p.val (S p) ∧ IsOpen (S p) ∧ p.val ∈ S p ∧ closure (S p) ⊆ L p) ∧
      F ⊆ ⋃ p ∈ a, S p ∧
      ∀ J : Set F, J.Nonempty → GeodesicBallLaws (m:=m) I G (⋂ p ∈ J, S p) := by
  classical
  choose W wnat wo wp wc wl using fun p : F =>
    actual_native_ball_at I G sm sym pos (e p) p.val (hc p) (L p) (lo p) (lp p)
  obtain ⟨Q,k,qprop,star⟩ := topological_star_windows hF W wo wp
  choose S sn so sp sc sl using fun p : F =>
    actual_native_ball_at I G sm sym pos (e p) p.val (hc p) (Q p ∩ L p)
      ((qprop p).1.inter (lo p)) ⟨(qprop p).2,lp p⟩
  have sq (p : F) : S p ⊆ Q p := fun x hx => (sc p (subset_closure hx)).1
  obtain ⟨a,ha⟩ := hF.elim_finite_subcover S so (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,sp ⟨x,hx⟩⟩)
  refine ⟨S,a,fun p => ⟨sn p,so p,sp p,fun x hx => (sc p hx).2⟩,ha,?_⟩
  intro J ne
  have compare (p q : F) (inter : (S p ∩ S q).Nonempty) : S q ⊆ W (k p) := by
    obtain ⟨x,hp,hq⟩ := inter
    exact fun z hz => star p q ⟨x,sq p hp,sq q hq⟩ (Or.inr (sq q hz))
  constructor
  · intro x hx y hy
    obtain ⟨c,c0,c1,cg,cm,_⟩ := mixed_connectors_of_comparison_window J ne S (fun p => W (k p))
      (NativeGeo (m:=m) I G) (fun p _ => (sl p).1) (fun p _ q _ => compare p q)
      (fun p _ => (wl (k p)).2) (mem_iInter₂.mp hx) (mem_iInter₂.mp hy)
    exact ⟨c,c0,c1,cg,fun t ht => mem_iInter₂.mpr fun p hp => cm p hp ht⟩
  · intro a b ag bg eq0 eq1 am bm
    obtain ⟨p,hp⟩ := ne
    exact (sl p).2 a b ag bg eq0 eq1 (fun t ht => mem_iInter₂.mp (am ht) p hp)
      (fun t ht => mem_iInter₂.mp (bm ht) p hp)
#print axioms finite_global_native_cover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
