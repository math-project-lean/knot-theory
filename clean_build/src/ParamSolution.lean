import ParamJetSmooth
import ParamActual
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1490000

open Set Filter Topology
open scoped ContDiff
namespace Knot036.Gaussian
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {I : Type*} [Fintype I]
local notation "Z" => (Fin 4 → ℝ)

private theorem slice_smooth {U : Set Y} {W V : Set Z} {y : Y} (hy : y ∈ U) (hv : V ⊆ W)
    (f : Y → Z → ℝ) (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (U ×ˢ W)) :
    ContDiffOn ℝ ∞ (f y) V := by
  have h : MapsTo (fun z => (y,z)) V (U ×ˢ W) := fun _ hz => ⟨hy,hv hz⟩
  exact hf.comp (contDiffOn_const.prodMk contDiffOn_id) h

private theorem finite_bound {α : Type*} [Fintype α] {β : Type*} (g : α → β → ℝ)
    (h : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, g i x ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, g i x ≤ C := by
  classical
  choose C hc hg using h
  exact ⟨∑ i,C i, Finset.sum_nonneg (fun i _ => hc i), fun i x =>
    (hg i x).trans (Finset.single_le_sum (f:=C) (fun j _ => hc j) (Finset.mem_univ i))⟩

private theorem same_bound {α : Type*} [Fintype α]
    (U : Set Y) (W : Set Z) (hu : IsOpen U) (hw : IsOpen W)
    (K : Set Y) (D : Set Z) (hk : IsCompact K) (hd : IsCompact D)
    (hku : K ⊆ U) (hdw : D ⊆ W) (n : ℕ) (f : α → Y → Z → ℝ)
    (hf : ∀ i, ContDiffOn ℝ ∞ (Function.uncurry (f i)) (U ×ˢ W)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i, ∀ y ∈ K, ∀ z ∈ D, ‖iteratedFDeriv ℝ n (f i y) z‖ ≤ L := by
  let g : α → (↥K × ↥D) → ℝ := fun i x => ‖iteratedFDeriv ℝ n (f i x.1.val) x.2.val‖
  have h (i : α) : ∃ L : ℝ, 0 ≤ L ∧ ∀ x, g i x ≤ L := by
    obtain ⟨L,hL,hc⟩ := partial_jet_bound U W hu hw K D hk hd hku hdw n (f i) (hf i)
    exact ⟨L,hL,fun x => hc _ x.1.property _ x.2.property⟩
  obtain ⟨L,hL,hc⟩ := finite_bound g h
  exact ⟨L,hL,fun i y hy z hz => hc i (⟨y,hy⟩,⟨z,hz⟩)⟩

theorem param_solution
    (U : Set Y) (W V : Set Z) (hu : IsOpen U) (hw : IsOpen W) (hv : IsOpen V)
    (hv0 : (0 : Z) ∈ V) (hcv : Convex ℝ V)
    (K : Set Y) (D : Set Z) (hk : IsCompact K) (hd : IsCompact D)
    (hku : K ⊆ U) (hvd : V ⊆ D) (hdw : D ⊆ W)
    (A : Y → I → I → Fin 4 → Fin 4 → Z → ℝ)
    (B : Y → I → I → Fin 4 → Z → ℝ) (C : Y → I → I → Z → ℝ)
    (hA0 : ∀ y ∈ K, ∀ i b j k, A y i b j k 0 = 0)
    (hA : ∀ i b j k, ContDiffOn ℝ ∞ (Function.uncurry (fun y => A y i b j k)) (U ×ˢ W))
    (hB : ∀ i b j, ContDiffOn ℝ ∞ (Function.uncurry (fun y => B y i b j)) (U ×ˢ W))
    (hC : ∀ i b, ContDiffOn ℝ ∞ (Function.uncurry (fun y => C y i b)) (U ×ˢ W))
    (a : I → ℝ) :
    ∃ p : Y → ℕ → I → Poly,
      (∀ y, solved 5 (smoothJet (A y) (B y) (C y)).correct a (p y)) ∧
      (∀ m i, ParamPoly U (fun y => p y m i)) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ K, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ x ∈ V, ∀ i : I,
        |actualHeat (fun i b j k => A y i b j k x) (fun i b j => B y i b j x)
          (fun i b => C y i b x) (p y) h x i| ≤ M * Real.exp (-(∑ j, (x j / h) ^ 2) / 8) := by
  classical
  let J := fun y => smoothJet (A y) (B y) (C y)
  have hvw := hvd.trans hdw
  have hj : ParamJet U J := param_smooth_jet U W hu hw (hvw hv0) A B C hA hB hC
  obtain ⟨p,hp,hpq⟩ := param_transport U J (fun _ => a) 5 hj (fun _ => continuousOn_const)
  refine ⟨p,hp,hpq,?_⟩
  have hJ : ParamJet K J := ⟨fun r i b j k => (hj.1 r i b j k).mono hku,
    fun r i b j => (hj.2.1 r i b j).mono hku,fun r i b => (hj.2.2 r i b).mono hku⟩
  obtain ⟨L₂,h₂,hM₂⟩ := same_bound U W hu hw K D hk hd hku hdw 6
    (fun (m : I × I × Fin 4 × Fin 4) y => A y m.1 m.2.1 m.2.2.1 m.2.2.2)
    (fun m => hA m.1 m.2.1 m.2.2.1 m.2.2.2)
  obtain ⟨L₁,h₁,hM₁⟩ := same_bound U W hu hw K D hk hd hku hdw 5
    (fun (m : I × I × Fin 4) y => B y m.1 m.2.1 m.2.2) (fun m => hB m.1 m.2.1 m.2.2)
  obtain ⟨L₀,h₀,hM₀⟩ := same_bound U W hu hw K D hk hd hku hdw 4
    (fun (m : I × I) y => C y m.1 m.2) (fun m => hC m.1 m.2)
  let L := L₂ + L₁ + L₀
  have hL : 0 ≤ L := by unfold L; positivity
  have ha : L₂ ≤ L := by unfold L; linarith
  have hb : L₁ ≤ L := by unfold L; linarith
  have hc : L₀ ≤ L := by unfold L; linarith
  choose M hM using fun i : I => param_actual_decay K hk J p hJ
    (fun m b => (hpq m b).mono hku) (fun y _ => ⟨a,hp y⟩) i L hL
  refine ⟨∑ i,M i,Finset.sum_nonneg (fun i _ => (hM i).1),?_⟩
  intro y hy h hh h1 x hx i
  have hs := (hM i).2 y hy h hh h1 x
    (fun i b j k => A y i b j k x) (fun i b j => B y i b j x) (fun i b => C y i b x)
    (fun b j k => smoothJet_second_remainder (A y) (B y) (C y) V hv hv0 hcv L hL h hh x hx i b j k
      (hA0 y hy i b j k) (slice_smooth (hku hy) hvw _ (hA i b j k))
      (fun z hz => (hM₂ (i,b,j,k) y hy z (hvd hz)).trans ha))
    (fun b j => smoothJet_first_remainder (A y) (B y) (C y) V hv hv0 hcv L hL h hh x hx i b j
      (slice_smooth (hku hy) hvw _ (hB i b j))
      (fun z hz => (hM₁ (i,b,j) y hy z (hvd hz)).trans hb))
    (fun b => smoothJet_potential_remainder (A y) (B y) (C y) V hv hv0 hcv L hL h hh x hx i b
      (slice_smooth (hku hy) hvw _ (hC i b))
      (fun z hz => (hM₀ (i,b) y hy z (hvd hz)).trans hc))
  exact hs.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f:=M) (fun j _ => (hM j).1) (Finset.mem_univ i)) (Real.exp_nonneg _))

#print axioms param_solution
end Knot036.Gaussian
end
