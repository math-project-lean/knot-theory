import Mathlib.Topology.Subpath
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Tactic

/-!
# Actual local path replacement (SOURCE_ONLY)

This file is a new draft.  It has not been registered, elaborated, kernel checked,
independently reviewed, or adopted.  No conclusion in this file is claimed as a
verified result.  The proof uses actual `Path` objects in inherited subspaces and
actual endpoint-relative `Path.Homotopic`; no path-replacement provider is assumed.
-/

noncomputable section

universe u

open Set unitInterval

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualLocalPathReplacement

variable {X : Type u} [TopologicalSpace X]

/-- Genuine geometric neighborhood data, including nonempty punctures via the
actual `PathConnectedSpace` class.  This is not a path-replacement hypothesis. -/
def PuncturedContractibleBasis (A : Set X) : Prop :=
  ∀ (x : X) (O : Set X), IsOpen O → x ∈ O →
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧
      ContractibleSpace ↥U ∧ PathConnectedSpace ↥(A ∩ U)

/-- An actual path whose image is in `U`, with the inherited subtype topology. -/
private def liftPath {U : Set X} {x y : X} (hx : x ∈ U) (hy : y ∈ U)
    (p : Path x y) (hp : ∀ s, p s ∈ U) :
    Path (⟨x, hx⟩ : U) ⟨y, hy⟩ where
  toFun := fun s => ⟨p s, hp s⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

private theorem liftPath_map {U : Set X} {x y : X}
    (hx : x ∈ U) (hy : y ∈ U) (p : Path x y) (hp : ∀ s, p s ∈ U) :
    (liftPath hx hy p hp).map continuous_subtype_val = p := by
  apply Path.ext
  funext s
  rfl

/-- Contractibility is used on literal subtype paths and the resulting relative
endpoint homotopy is mapped along the literal subtype inclusion. -/
private theorem homotopic_of_mem_contractible {U : Set X}
    [ContractibleSpace ↥U] {x y : X} (p q : Path x y)
    (hp : ∀ s, p s ∈ U) (hq : ∀ s, q s ∈ U) : p.Homotopic q := by
  have hx : x ∈ U := by simpa only [p.source] using hp 0
  have hy : y ∈ U := by simpa only [p.target] using hp 1
  have h := (SimplyConnectedSpace.paths_homotopic
    (liftPath hx hy p hp) (liftPath hx hy q hq)).map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))
  simpa only [liftPath_map] using h

private theorem trans_mem {U : Set X} {x y z : X}
    (p : Path x y) (q : Path y z)
    (hp : ∀ s, p s ∈ U) (hq : ∀ s, q s ∈ U) :
    ∀ s, (p.trans q) s ∈ U := by
  intro s
  have h : (p.trans q) s ∈ Set.range (p.trans q) := Set.mem_range_self s
  rw [Path.trans_range] at h
  rcases h with ⟨t, ht⟩ | ⟨t, ht⟩
  · rw [← ht]
    exact hp t
  · rw [← ht]
    exact hq t

/-- At a point in two adjacent opens, move into `A` inside their intersection.
If the original point already belongs to `A`, the move is literally constant. -/
private theorem endpointDetour {A : Set X} (hB : PuncturedContractibleBasis A)
    {O : Set X} (hO : IsOpen O) {z : X} (hz : z ∈ O) :
    ∃ a : A, ∃ r : Path (a : X) z,
      (∀ s, r s ∈ O) ∧ (z ∈ A → (a : X) = z) ∧
      (z ∈ A → ∀ s, r s = z) := by
  classical
  by_cases hzA : z ∈ A
  · exact ⟨⟨z, hzA⟩, Path.refl z, (fun _ => hz),
      (fun _ => rfl), (fun _ _ => rfl)⟩
  · obtain ⟨W, _, hzW, hWO, hWc, hWp⟩ := hB z O hO hz
    let : ContractibleSpace ↥W := hWc
    let : PathConnectedSpace ↥(A ∩ W) := hWp
    let w : ↥(A ∩ W) := Classical.choice (inferInstance : Nonempty ↥(A ∩ W))
    let a : A := ⟨(w : X), w.property.1⟩
    let rW : Path (⟨(a : X), w.property.2⟩ : W) ⟨z, hzW⟩ :=
      PathConnectedSpace.somePath _ _
    refine ⟨a, rW.map continuous_subtype_val, ?_, ?_, ?_⟩
    · intro s
      exact hWO (rW s).property
    · intro h
      exact (hzA h).elim
    · intro h
      exact (hzA h).elim

/-- Path connectedness of the actual puncture supplies a genuine path in `A`
whose literal image is contained in the chosen ambient neighborhood. -/
private theorem punctureSegment {A U : Set X}
    [PathConnectedSpace ↥(A ∩ U)] (a b : A)
    (ha : (a : X) ∈ U) (hb : (b : X) ∈ U) :
    ∃ q : Path a b, ∀ s, (q s : X) ∈ U := by
  let v : Path (⟨(a : X), ⟨a.property, ha⟩⟩ : ↥(A ∩ U))
      ⟨(b : X), ⟨b.property, hb⟩⟩ := PathConnectedSpace.somePath _ _
  let f : ↥(A ∩ U) → A := fun z => ⟨(z : X), z.property.1⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  exact ⟨v.map hf, fun s => (v s).property.2⟩

/-- Finite endpoint-detour bookkeeping in actual path homotopies.
The local relation is `r_i · F_i ~ inclusion(G_i) · r_(i+1)`.
This induction composes precisely those homotopies; no quotient is used. -/
private theorem concat_detour {A : Set X} {n : ℕ}
    (v : Fin (n + 1) → X) (a : Fin (n + 1) → A)
    (r : (i : Fin (n + 1)) → Path (a i : X) (v i))
    (F : (i : Fin n) → Path (v i.castSucc) (v i.succ))
    (G : (i : Fin n) → Path (a i.castSucc) (a i.succ))
    (h : ∀ i, ((r i.castSucc).trans (F i)).Homotopic
      (((G i).map continuous_subtype_val).trans (r i.succ))) :
    (((Path.concat a G).map continuous_subtype_val).trans (r (Fin.last n))).Homotopic
      ((r 0).trans (Path.concat v F)) := by
  induction n with
  | zero =>
    simp only [Path.concat_zero]
    change ((Path.refl (a 0 : X)).trans (r 0)).Homotopic
      ((r 0).trans (Path.refl (v 0)))
    exact (Path.Homotopic.refl_trans (r 0)).trans
      (Path.Homotopic.trans_refl (r 0)).symm
  | succ n ih =>
    let Q := (Path.concat (a ∘ Fin.castSucc) (fun i => G i.castSucc)).map
      continuous_subtype_val
    let P := Path.concat (v ∘ Fin.castSucc) (fun i => F i.castSucc)
    have h1 := Path.Homotopic.trans_assoc Q
      ((G (Fin.last n)).map continuous_subtype_val) (r (Fin.last (n + 1)))
    have h2 := (Path.Homotopic.refl Q).hcomp (h (Fin.last n)).symm
    have h3 := (Path.Homotopic.trans_assoc Q
      (r (Fin.last n).castSucc) (F (Fin.last n))).symm
    have h4 := (ih (v ∘ Fin.castSucc) (a ∘ Fin.castSucc)
      (fun i => r i.castSucc) (fun i => F i.castSucc)
      (fun i => G i.castSucc) (fun i => h i.castSucc)).hcomp
        (Path.Homotopic.refl (F (Fin.last n)))
    have h5 := Path.Homotopic.trans_assoc (r 0) P (F (Fin.last n))
    have hmap := Path.map_trans
      (Path.concat (a ∘ Fin.castSucc) (fun i => G i.castSucc))
      (G (Fin.last n)) continuous_subtype_val
    have hconcat : (Path.concat a G).map continuous_subtype_val =
        Q.trans ((G (Fin.last n)).map continuous_subtype_val) := by
      exact (congrArg
        (fun z : Path (a 0) (a (Fin.last (n + 1))) =>
          z.map continuous_subtype_val) (Path.concat_succ a G)).trans hmap
    rw [hconcat, Path.concat_succ]
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- Every actual ambient path with endpoints in `A` is homotopic relative to
its original endpoints to the literal inclusion of an actual path in `A`.

`hA` is retained in the geometric consumer contract.  The stated basis condition
in fact suffices for this conclusion without using openness of `A` itself.

SOURCE_ONLY: this complete proof text has not been run through Lean. -/
theorem actual_path_replacement {A : Set X} (_hA : IsOpen A)
    (hB : PuncturedContractibleBasis A)
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) (p : Path x y) :
    ∃ q : Path (⟨x, hx⟩ : A) ⟨y, hy⟩,
      (q.map continuous_subtype_val).Homotopic p := by
  classical
  choose U hUopen hUmem hUsub hUcontract hUpuncture using
    fun z : X => hB z Set.univ isOpen_univ (Set.mem_univ z)
  obtain ⟨t, ht0, htmono, ⟨N, hN⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun z => (hUopen z).preimage p.continuous)
      (fun s _ => Set.mem_iUnion.mpr ⟨p s, hUmem (p s)⟩)
  choose c hc using hsub
  let V : ℕ → Set X := fun n => U (c n)
  have hVopen (n : ℕ) : IsOpen (V n) := hUopen (c n)
  have hVcontract (n : ℕ) : ContractibleSpace ↥(V n) := hUcontract (c n)
  have hVpuncture (n : ℕ) : PathConnectedSpace ↥(A ∩ V n) := hUpuncture (c n)
  have hVright (n : ℕ) : p (t n) ∈ V n :=
    hc n ⟨le_rfl, htmono (Nat.le_succ n)⟩
  have hVleft (n : ℕ) : p (t n) ∈ V (n - 1) := by
    cases n with
    | zero => exact hVright 0
    | succ n =>
      exact hc n ⟨htmono (Nat.le_succ n), le_rfl⟩
  choose a r hr ha hrconstant using fun n : ℕ =>
    endpointDetour hB ((hVopen n).inter (hVopen (n - 1)))
      ⟨hVright n, hVleft n⟩
  have haV (n : ℕ) : (a n : X) ∈ V n := by
    simpa only [(r n).source] using (hr n 0).1
  have haVnext (n : ℕ) : (a (n + 1) : X) ∈ V n := by
    simpa only [Nat.add_sub_cancel, (r (n + 1)).source] using (hr (n + 1) 0).2
  have hsegment (n : ℕ) : ∃ q : Path (a n) (a (n + 1)),
      ∀ s, (q s : X) ∈ V n := by
    let : PathConnectedSpace ↥(A ∩ V n) := hVpuncture n
    exact punctureSegment (a n) (a (n + 1)) (haV n) (haVnext n)
  choose g hg using hsegment
  have hpseg (n : ℕ) : ∀ s,
      p.subpath (t n) (t (n + 1)) s ∈ V n := by
    intro s
    have hs : p.subpath (t n) (t (n + 1)) s ∈
        Set.range (p.subpath (t n) (t (n + 1))) := Set.mem_range_self s
    rw [Path.range_subpath_of_le _ _ _ (htmono (Nat.le_succ n))] at hs
    rcases hs with ⟨s, hs, hps⟩
    rw [← hps]
    exact hc n hs
  have hlocal (n : ℕ) :
      ((r n).trans (p.subpath (t n) (t (n + 1)))).Homotopic
        (((g n).map continuous_subtype_val).trans (r (n + 1))) := by
    let : ContractibleSpace ↥(V n) := hVcontract n
    apply homotopic_of_mem_contractible (U := V n)
    · exact trans_mem _ _ (fun s => (hr n s).1) (hpseg n)
    · exact trans_mem _ _ (hg n)
        (fun s => by simpa only [Nat.add_sub_cancel] using (hr (n + 1) s).2)
  let aa : Fin (N + 1) → A := fun i => a i.val
  let vv : Fin (N + 1) → X := fun i => p (t i.val)
  let rr : (i : Fin (N + 1)) → Path (aa i : X) (vv i) := fun i => r i.val
  let FF : (i : Fin N) → Path (vv i.castSucc) (vv i.succ) :=
    fun i => p.subpath (t i.val) (t (i.val + 1))
  let GG : (i : Fin N) → Path (aa i.castSucc) (aa i.succ) := fun i => g i.val
  let Q : Path (a 0) (a N) := Path.concat aa GG
  let P : Path (p (t 0)) (p (t N)) := Path.concat vv FF
  have H := concat_detour vv aa rr FF GG (fun i => hlocal i.val)
  change (((Q.map continuous_subtype_val).trans (r N))).Homotopic
    ((r 0).trans P) at H
  have hp0 : p (t 0) = x := by rw [ht0]; exact p.source
  have hNt : t N = 1 := hN N le_rfl
  have hpN : p (t N) = y := by rw [hNt]; exact p.target
  have hz0 : p (t 0) ∈ A := by rw [hp0]; exact hx
  have hzN : p (t N) ∈ A := by rw [hpN]; exact hy
  have ha0 : (a 0 : X) = x := (ha 0 hz0).trans hp0
  have haN : (a N : X) = y := (ha N hzN).trans hpN
  let q : Path (⟨x, hx⟩ : A) ⟨y, hy⟩ := Q.cast
    (Subtype.ext ha0.symm) (Subtype.ext haN.symm)
  have hL :
      (((Q.map continuous_subtype_val).trans (r N)).cast ha0.symm hpN.symm) =
        (q.map continuous_subtype_val).trans (Path.refl y) := by
    rw [Path.cast_trans (Q.map continuous_subtype_val) (r N)
      ha0.symm haN.symm hpN.symm]
    have hrN : (r N).cast haN.symm hpN.symm = Path.refl y := by
      apply Path.ext
      funext s
      exact (hrconstant N hzN s).trans hpN
    rw [hrN]
    rfl
  have hR : ((r 0).trans P).cast ha0.symm hpN.symm =
      (Path.refl x).trans (P.cast hp0.symm hpN.symm) := by
    rw [Path.cast_trans (r 0) P ha0.symm hp0.symm hpN.symm]
    have hr0 : (r 0).cast ha0.symm hp0.symm = Path.refl x := by
      apply Path.ext
      funext s
      exact (hrconstant 0 hz0 s).trans hp0
    rw [hr0]
  have hP : P.Homotopic (p.subpath (t 0) (t N)) :=
    Path.Homotopic.concat_subpath p (fun i : Fin (N + 1) => t i.val)
  have hPcast := hP.pathCast hp0.symm hpN.symm
  have hpcast : (p.subpath (t 0) (t N)).cast hp0.symm hpN.symm = p := by
    apply Path.ext
    funext s
    change p.subpath (t 0) (t N) s = p s
    rw [ht0, hNt, Path.subpath_zero_one]
    rfl
  rw [hpcast] at hPcast
  have Hcast := H.pathCast ha0.symm hpN.symm
  rw [hL, hR] at Hcast
  refine ⟨q, ?_⟩
  exact (Path.Homotopic.trans_refl (q.map continuous_subtype_val)).symm.trans
    (Hcast.trans ((Path.Homotopic.refl_trans (P.cast hp0.symm hpN.symm)).trans hPcast))

end KnotHolonomy.ProofExecution20261021.Task0304ActualLocalPathReplacement


namespace KnotHolonomy.ProofExecution20261021.Task0304ActualLocalPathReplacement

theorem native_data_full_type_00 :
    ((@PuncturedContractibleBasis.{u} : ∀ {X : Type u} [instTopologicalSpaceX : TopologicalSpace X], Set X → Prop) = @PuncturedContractibleBasis.{u}) := rfl

end KnotHolonomy.ProofExecution20261021.Task0304ActualLocalPathReplacement
