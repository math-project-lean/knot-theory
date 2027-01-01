import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11ClosedNativeConnector
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07GlobalNativeCover
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
open GC02 GC03 GC04 GC05 GC06 GC07
variable {m : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
theorem different_centers_closed_star (G : FibreTensor (M:=M) I) (sm : ChartSmoothTensorOn I G univ)
    (sym : ∀ q u v,G q u v = G q v u) (pos : ∀ q v,v ≠ 0 → 0 < G q v v)
    (K : Set M) (kc : IsCompact K) (e : K → OrdinaryChart (M:=M) I m) (ec : ∀ p : K,p.val ∈ (e p).chart.source)
    (U : K → Set M) (uo : ∀ p,IsOpen (U p)) (ku : ∀ p : K,p.val ∈ U p) :
    ∃ (P : (p : K) → ClosedNativePatch I G (e p) p.val) (a : Finset K),
      (∀ p : K,p.val ∈ (P p).inside ∧ (P p).carrier ⊆ U p) ∧
      K ⊆ interior (⋃ p ∈ a,(P p).carrier) ∧ IsCompact (⋃ p ∈ a,(P p).carrier) ∧
      ∀ J : Set K, ∀ j ∈ J, ∀ x ∈ (⋂ q ∈ J,(P q).carrier),
        StarConvex ℝ 0 ((P j).coord x '' (⋂ q ∈ J,(P q).carrier)) := by
  classical
  choose W wb wo wp _ wl using fun p : K => actual_native_ball_at I G sm sym pos (e p) p.val (ec p) (U p) (uo p) (ku p)
  obtain ⟨Q,k,qo,star⟩ := topological_star_windows kc W wo wp
  choose P center fit using fun p : K => build_closed_native_patch I G sm sym pos (e p) p.val (ec p)
    (Q p ∩ U p) ((qo p).1.inter (uo p)) ⟨(qo p).2,ku p⟩
  obtain ⟨a,ha⟩ := kc.elim_finite_subcover (fun p => (P p).inside) (fun p => (P p).inside_open)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,center _⟩)
  refine ⟨P,a,fun p => ⟨center p,fun _ h => (fit p h).2⟩,?_,
    (isClosed_biUnion_finset (fun p _ => (P p).carrier_compact.isClosed)).isCompact,?_⟩
  · intro x hx; obtain ⟨p,hp,hh⟩ := mem_iUnion₂.mp (ha hx)
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset ((P p).inside_open.mem_nhds hh)
      (fun y hy => mem_iUnion₂.mpr ⟨p,hp,(P p).inside_sub hy⟩))
  · intro J j hj x hx z hz α β hα hβ hsum
    obtain ⟨y,hy,rfl⟩ := hz
    have xx := mem_iInter₂.mp hx
    have yy := mem_iInter₂.mp hy
    have gt (q : K) (hq : q ∈ J) := (P q).curve_laws sm sym pos x y (xx q hq) (yy q hq)
    have ht : β ∈ Icc (0:ℝ) 1 := ⟨hβ,by linarith⟩
    refine ⟨(P j).curve x y β,?_,by rw [(gt j hj).2.2.2.2 β ht,smul_zero,zero_add]⟩
    apply mem_iInter₂.mpr
    intro q hq
    have meet : (Q j ∩ Q q).Nonempty := ⟨x,(fit j (xx j hj)).1,(fit q (xx q hq)).1⟩
    have ww := star j q meet
    have eq := (wl (k j)).2 _ _ (gt j hj).2.2.1 (gt q hq).2.2.1
      ((gt j hj).1.trans (gt q hq).1.symm) ((gt j hj).2.1.trans (gt q hq).2.1.symm)
      (fun t h => ww (Or.inl (fit j ((gt j hj).2.2.2.1 h)).1))
      (fun t h => ww (Or.inr (fit q ((gt q hq).2.2.2.1 h)).1))
    rw [eq ht]
    exact (gt q hq).2.2.2.1 ht
#print axioms different_centers_closed_star
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
