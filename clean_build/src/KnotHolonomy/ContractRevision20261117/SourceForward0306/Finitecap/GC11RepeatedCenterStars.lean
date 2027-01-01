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
/-- Repeated centers are allowed: a rectangle may use a different small radius
at the same first coordinate depending on its second coordinate. -/
theorem indexed_closed_stars (G : FibreTensor (M:=M) I) (sm : ChartSmoothTensorOn I G univ)
    (sym : ∀ q u v,G q u v = G q v u) (pos : ∀ q v,v ≠ 0 → 0 < G q v v)
    {ι : Type*} (c : ι → M) (e : M → OrdinaryChart (M:=M) I m) (ec : ∀ q,q ∈ (e q).chart.source)
    (U : ι → Set M) (uo : ∀ p,IsOpen (U p)) (ku : ∀ p,c p ∈ U p) :
    ∃ P : (p : ι) → ClosedNativePatch I G (e (c p)) (c p),
      (∀ p,c p ∈ (P p).inside ∧ (P p).carrier ⊆ U p) ∧
      ∀ J : Set ι, ∀ j ∈ J, ∀ x ∈ (⋂ q ∈ J,(P q).carrier),
        StarConvex ℝ 0 ((P j).coord x '' (⋂ q ∈ J,(P q).carrier)) := by
  classical
  let z (p : ι) : (univ : Set M) := ⟨c p,mem_univ _⟩
  choose W wb wo wp _ wl using fun p : (univ : Set M) =>
    actual_native_ball_at I G sm sym pos (e p.val) p.val (ec p.val) univ isOpen_univ (mem_univ _)
  obtain ⟨Q,k,qo,star⟩ := topological_star_windows isCompact_univ W wo wp
  choose P center fit using fun p : ι => build_closed_native_patch I G sm sym pos (e (c p)) (c p) (ec _)
    (Q (z p) ∩ U p) ((qo _).1.inter (uo p)) ⟨(qo (z p)).2,ku p⟩
  refine ⟨P,fun p => ⟨center p,fun _ h => (fit p h).2⟩,?_⟩
  intro J j hj x hx z hz α β hα hβ hsum
  obtain ⟨y,hy,rfl⟩ := hz
  have xx := mem_iInter₂.mp hx
  have yy := mem_iInter₂.mp hy
  have gt (q : ι) (hq : q ∈ J) := (P q).curve_laws sm sym pos x y (xx q hq) (yy q hq)
  have ht : β ∈ Icc (0:ℝ) 1 := ⟨hβ,by linarith⟩
  refine ⟨(P j).curve x y β,?_,by rw [(gt j hj).2.2.2.2 β ht,smul_zero,zero_add]⟩
  apply mem_iInter₂.mpr
  intro q hq
  have meet : (Q (z j) ∩ Q (z q)).Nonempty := ⟨x,(fit j (xx j hj)).1,(fit q (xx q hq)).1⟩
  have ww := star (z j) (z q) meet
  have eq := (wl (k (z j))).2 _ _ (gt j hj).2.2.1 (gt q hq).2.2.1
    ((gt j hj).1.trans (gt q hq).1.symm) ((gt j hj).2.1.trans (gt q hq).2.1.symm)
    (fun t h => ww (Or.inl (fit j ((gt j hj).2.2.2.1 h)).1))
    (fun t h => ww (Or.inr (fit q ((gt q hq).2.2.2.1 h)).1))
  rw [eq ht]
  exact (gt q hq).2.2.2.1 ht
#print axioms indexed_closed_stars
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
