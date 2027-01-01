import LocalPair
import MateColumns
import DirectIndex

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false

open Filter Topology Set MeasureTheory
open scoped ContDiff RealInnerProductSpace InnerProductSpace
namespace Knot036.Chart
open ShortIndex
variable {σ τ α : Type*} [AddCommGroup σ] [Module ℝ σ] [AddCommGroup τ] [Module ℝ τ]
  [MeasurableSpace α] {μ : Measure α} (P : Excision.Piece σ τ)
  (u l : TimeFamily μ P.H) (c : TimeFamily μ P.Y)
  (v m : TimeFamily μ P.Y) (e : TimeFamily μ P.H)

/-- One chart at each centre. The two test columns have no
equivariance requirement before synthesis. -/
def in_coordinates : Prop :=
  ∀ (t : ℝ) (p : α), ∃ (U : Set Plane) (A : FirstMatrix) (B : ZeroMatrix)
      (S : LocalL2 →L[ℝ] P.H) (T : LocalL2 →L[ℝ] P.Y) (f g : Plane → Fibre),
    LocalPair P U A B S T ∧ TestIn U f ∧ TestIn U g ∧
    u.val t p = S (bin f) ∧ c.val t p = T (bin (operate A B f)) ∧
    l.val t p = S (bin (reverseOp A B (operate A B f))) ∧
    v.val t p = T (bin g) ∧ e.val t p = S (bin (reverseOp A B g)) ∧
    m.val t p = T (bin (operate A B (reverseOp A B g)))

theorem in_coordinates.graph (h : in_coordinates P u l c v m e) (hc : c.Regular) (he : e.Regular) :
    ∃ a b : TimeFamily μ P.X,
      a.image P.J = u ∧ a.image P.D = c ∧ b.image P.J = e ∧ b.image P.D = m ∧
      GreenColumns P a l b v := by
  obtain ⟨a,ha,ha'⟩ := mate_columns P u c (by
    intro t p
    obtain ⟨U,A,B,S,T,f,g,q,hf,_,hu,hc',_⟩ := h t p
    rw [hu,hc']
    exact q.primal f hf)
  obtain ⟨b,hb,hb'⟩ := mate_columns P e m (by
    intro t p
    obtain ⟨U,A,B,S,T,f,g,q,_,hg,_,_,_,_,hv,hm⟩ := h t p
    rw [hv,hm]
    exact q.primal _ (hg.reverse A B q.opened q.smoothA q.smoothB))
  refine ⟨a,b,ha,ha',hb,hb',⟨?_,?_,ha'.symm ▸ hc,hb.symm ▸ he⟩⟩
  · filter_upwards with p
    intro t _ x
    obtain ⟨U,A,B,S,T,f,g,q,hf,_,_,hD,hl,_⟩ := h t p
    change inner ℝ _ _ = inner ℝ ((a.image P.D).val t p) _
    rw [ha',hD,hl,real_inner_comm,real_inner_comm (P.D (P.src x))]
    exact (q.dual _ (hf.forward A B q.opened q.smoothA q.smoothB) x).symm
  · filter_upwards with p
    intro t _ x
    obtain ⟨U,A,B,S,T,f,g,q,_,hg,_,_,_,hv,hE,_⟩ := h t p
    change inner ℝ _ _ = inner ℝ _ ((b.image P.J).val t p)
    rw [hb,hE,hv]
    exact q.dual g hg x

theorem coordinate_index
    {j : P.H →ₗᵢ[ℝ] Lp ℝ 2 μ} {k : P.Y →ₗᵢ[ℝ] Lp ℝ 2 μ}
    {T M : ℝ} {r : TimeFamily μ P.H} {w : TimeFamily μ P.Y}
    (hd : DenseRange (fun i => P.J (P.src i)))
    (h : in_coordinates P u l c v m e) (hc : c.Regular) (he : e.Regular)
    (hu : Evolution j (fun i => P.J (P.src i)) u l r T M)
    (hv : Evolution k P.tgt v m w T M)
    (h₁ : ∀ s ∈ Ioc 0 T, ‖c.atTime 0 s‖ ≤ M / Real.sqrt s)
    (h₂ : ∀ s ∈ Ioc 0 T, ‖e.atTime 0 s‖ ≤ M / Real.sqrt s)
    {d d' : ℝ → α → ℝ} (D : ReturnValue u r T d) (D' : ReturnValue v w T d')
    {I : Type*} {F : Filter I} {t : I → ℝ}
    (ht : ∀ i, t i ∈ Ioc 0 T) (hlim : Tendsto t F (𝓝 0)) :
    P.D.IsFredholm ∧ IsCompactOperator P.J ∧ Function.Injective P.J ∧
    Tendsto (fun i => (∫ p, d (2*t i) p ∂μ) - ∫ q, d' (2*t i) q ∂μ) F (𝓝 (P.D.index : ℝ)) := by
  obtain ⟨a,b,ha,ha',hb,hb',G⟩ := in_coordinates.graph P u l c v m e h hc he
  subst u c e m
  exact G.direct_index hd hu hv h₁ h₂ D D' ht hlim

#print axioms in_coordinates
#print axioms in_coordinates.graph
#print axioms coordinate_index
end Knot036.Chart
end
