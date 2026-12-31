import KnotHolonomy.ProofExecution20261113.OriginalASingleInvertibleOrbitTestGivesTheUniqueSmoothLocalSlice
import KnotHolonomy.ProofExecution20261113.OriginalFinitePhysicalDirectionsSupplyTheSameStableMixedParameterLift

noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 35000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheFredholmCoordinatesCompactifyOnlyTheChosenPerturbationSequence

universe u v w

set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 95000
section

variable {E : Type u} {Y : Type v} {P : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem triangularKernel
    (A : E →L[ℝ] Y) (κ : E →L[ℝ] A.ker) (ρ : Y →L[ℝ] A.range)
    (hκ : ∀ k : A.ker, κ k.val = k)
    (hρ : ∀ z : A.range, ρ z.val = z)
    (D : E × P →L[ℝ] Y) (hA : ∀ u, D (u, 0) = A u)
    (T : E × P →L[ℝ] (A.ker × A.range) × P)
    (hT : ∀ u v, T (u, v) = ((κ u, ρ (D (u, v))), v)) :
    T.ker = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨u, v⟩ hz
  change T (u, v) = 0 at hz
  rw [hT] at hz
  have hv : v = 0 := congrArg Prod.snd hz
  subst v
  have hk : κ u = 0 := congrArg Prod.fst (congrArg Prod.fst hz)
  have hw : ρ (D (u, 0)) = 0 := congrArg Prod.snd (congrArg Prod.fst hz)
  rw [hA] at hw
  let y : A.range := ⟨A u, u, rfl⟩
  have hy : y = 0 := (hρ y).symm.trans hw
  have hu : A u = 0 := congrArg Subtype.val hy
  let k : A.ker := ⟨u, hu⟩
  have hke : k = 0 := (hκ k).symm.trans hk
  have hu0 : u = 0 := congrArg Subtype.val hke
  exact Prod.ext hu0 rfl

private theorem triangularRange
    (A : E →L[ℝ] Y) (κ : E →L[ℝ] A.ker) (ρ : Y →L[ℝ] A.range)
    (hκ : ∀ k : A.ker, κ k.val = k)
    (hρ : ∀ z : A.range, ρ z.val = z)
    (D : E × P →L[ℝ] Y) (hA : ∀ u, D (u, 0) = A u)
    (T : E × P →L[ℝ] (A.ker × A.range) × P)
    (hT : ∀ u v, T (u, v) = ((κ u, ρ (D (u, v))), v)) :
    T.range = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  rintro ⟨⟨k, y⟩, v⟩
  let b := D (0, v)
  let w := y - ρ b
  obtain ⟨u, hu⟩ := w.property
  change A u = w.val at hu
  let c := k - κ u
  have hc : A c.val = 0 := c.property
  have hfirst : κ (u + c.val) = k := by
    rw [map_add, hκ]
    rw [add_comm]
    exact sub_add_cancel _ _
  have hsecond : ρ (D (u + c.val, v)) = y := by
    have hsplit : (u + c.val, v) = (u + c.val, (0 : P)) + (0, v) := by
      exact Prod.ext (add_zero _).symm (zero_add _).symm
    have hau : A (u + c.val) = w.val := by
      rw [map_add A, hc, add_zero, hu]
    rw [hsplit, map_add D, hA, hau, map_add ρ, hρ w]
    exact sub_add_cancel _ _
  refine ⟨(u + c.val, v), ?_⟩
  change T (u + c.val, v) = ((k, y), v)
  rw [hT, hfirst, hsecond]

private theorem coordinateDerivative
    [CompleteSpace E] [CompleteSpace Y] [CompleteSpace P]
    (H : E × P → Y) (x : E × P)
    (A : E →L[ℝ] Y) (hFred : A.IsFredholm)
    (κ : E →L[ℝ] A.ker) (ρ : Y →L[ℝ] A.range)
    (hκ : ∀ k : A.ker, κ k.val = k)
    (hρ : ∀ z : A.range, ρ z.val = z)
    (D : E × P →L[ℝ] Y) (hD : HasFDerivAt H D x)
    (hA : ∀ u, D (u, 0) = A u) :
    ∃ T : (E × P) ≃L[ℝ] ((A.ker × A.range) × P),
      HasFDerivAt (fun z : E × P => ((κ z.1, ρ (H z)), z.2))
        T.toContinuousLinearMap x := by
  let _ : CompleteSpace A.ker := A.isClosed_ker.completeSpace_coe
  let _ : CompleteSpace A.range := hFred.isClosed_range.completeSpace_coe
  let fst := ContinuousLinearMap.fst ℝ E P
  let snd := ContinuousLinearMap.snd ℝ E P
  let T := ((κ.comp fst).prod (ρ.comp D)).prod snd
  have hT (u : E) (v : P) : T (u, v) = ((κ u, ρ (D (u, v))), v) := rfl
  have hi := triangularKernel A κ ρ hκ hρ D hA T hT
  have hs := triangularRange A κ ρ hκ hρ D hA T hT
  refine ⟨ContinuousLinearEquiv.ofBijective T hi hs, ?_⟩
  have hρD : HasFDerivAt (fun z => ρ (H z)) (ρ.comp D) x :=
    ρ.hasFDerivAt.comp x hD
  have hd : HasFDerivAt (fun z : E × P => ((κ z.1, ρ (H z)), z.2)) T x :=
    ((κ.comp fst).hasFDerivAt.prodMk hρD).prodMk snd.hasFDerivAt
  exact hd

omit [NormedSpace ℝ P] in
private theorem compactZeros
    (H : E × P → Y) (x : E × P)
    (A : E →L[ℝ] Y) [FiniteDimensional ℝ A.ker]
    (κ : E →L[ℝ] A.ker) (ρ : Y →L[ℝ] A.range)
    (e : OpenPartialHomeomorph (E × P) ((A.ker × A.range) × P))
    (he : ∀ z, e z = ((κ z.1, ρ (H z)), z.2))
    (S : Set (E × P)) (hS : IsClosed S) (hH : ContinuousOn H S)
    (hs : S ⊆ e.source)
    (hb : ∀ z ∈ S, κ z.1 ∈ Metric.closedBall (κ x.1) 1)
    (W : Set ((A.ker × A.range) × P)) (hW : IsClosed W)
    (ht : W ⊆ e.target) (hi : ∀ z ∈ S, e z ∈ W)
    (K : Set P) (hK : IsCompact K) :
    IsCompact {z : E × P | z ∈ S ∧ z.2 ∈ K ∧ H z = 0} := by
  let _ : ProperSpace A.ker := FiniteDimensional.proper ℝ A.ker
  let B := Metric.closedBall (κ x.1) 1
  let C := ((B ×ˢ ({0} : Set A.range)) ×ˢ K) ∩ W
  have hB : IsCompact B := isCompact_closedBall _ _
  have hc : IsCompact C :=
    ((hB.prod isCompact_singleton).prod hK).inter_right hW
  have hinv : ContinuousOn e.symm C :=
    e.continuousOn_symm.mono (fun _ hp => ht hp.2)
  have hz : IsClosed {z : E × P | z ∈ S ∧ z.2 ∈ K ∧ H z = 0} := by
    have hpair : ContinuousOn (fun z : E × P => (z.2, H z)) S :=
      continuous_snd.continuousOn.prodMk hH
    exact hpair.preimage_isClosed_of_isClosed hS
      (hK.isClosed.prod (isClosed_singleton (x := (0 : Y))))
  apply (hc.image_of_continuousOn hinv).of_isClosed_subset hz
  rintro z ⟨hSz, hKz, hHz⟩
  refine ⟨e z, ⟨?_, hi z hSz⟩, e.left_inv (hs hSz)⟩
  rw [he, hHz, map_zero]
  exact ⟨⟨hb z hSz, rfl⟩, hKz⟩

private theorem shrinkCoordinateBall
    (H : E × P → Y) (x : E × P)
    (hx : H x = 0) (hd : ContDiffAt ℝ 1 H x)
    (A : E →L[ℝ] Y) [FiniteDimensional ℝ A.ker]
    (κ : E →L[ℝ] A.ker) (ρ : Y →L[ℝ] A.range)
    (e : OpenPartialHomeomorph (E × P) ((A.ker × A.range) × P))
    (he : ∀ z, e z = ((κ z.1, ρ (H z)), z.2))
    (hxS : x ∈ e.source)
    (D : Set (E × P)) (hD : D ∈ 𝓝 x) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ D ∩ e.source ∧
      ∀ K : Set P, IsCompact K →
        IsCompact {z : E × P | z ∈ Metric.closedBall x r ∧ z.2 ∈ K ∧ H z = 0} := by
  let y : (A.ker × A.range) × P := ((κ x.1, 0), x.2)
  have hy : e x = y := by
    simpa only [hx, map_zero] using he x
  have hyt : y ∈ e.target := hy ▸ e.map_source hxS
  obtain ⟨d, hdpos, htarget⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (e.open_target.mem_nhds hyt)
  let W := Metric.closedBall y d
  have hnear : W ∈ 𝓝 (e x) := by
    rw [hy]
    exact Metric.closedBall_mem_nhds _ hdpos
  have him : ∀ᶠ z in 𝓝 x, e z ∈ W :=
    (e.continuousAt hxS).preimage_mem_nhds hnear
  have hbound : ∀ᶠ z in 𝓝 x, κ z.1 ∈ Metric.closedBall (κ x.1) 1 :=
    (κ.continuous.comp continuous_fst).continuousAt.preimage_mem_nhds
      (Metric.closedBall_mem_nhds _ zero_lt_one)
  have hall : ∀ᶠ z in 𝓝 x, z ∈ D ∩ e.source ∧ ContinuousAt H z ∧
      κ z.1 ∈ Metric.closedBall (κ x.1) 1 ∧ e z ∈ W := by
    filter_upwards [hD, e.open_source.mem_nhds hxS, hd.eventually (by simp),
      hbound, him] with z hz hs hc hb hi
    exact ⟨⟨hz, hs⟩, hc.continuousAt, hb, hi⟩
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hall
  refine ⟨r, hr, fun _ hz => (hsub hz).1, ?_⟩
  exact compactZeros H x A κ ρ e he (Metric.closedBall x r) Metric.isClosed_closedBall
    (fun _ hz => (hsub hz).2.1.continuousWithinAt)
    (fun _ hz => (hsub hz).1.2)
    (fun _ hz => (hsub hz).2.2.1)
    W Metric.isClosed_closedBall htarget (fun _ hz => (hsub hz).2.2.2)

end

theorem the_fredholm_coordinates_compactify_only_the_chosen_perturbation_sequence :
    ∀ (E : Type u) (Y : Type v) (P : Type w)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
      (H : E × P → Y) (x : E × P),
    H x = 0 → ContDiffAt ℝ 1 H x →
    let A := (fderiv ℝ H x).comp (ContinuousLinearMap.inl ℝ E P)
    A.IsFredholm →
    ∃ (κ : E →L[ℝ] A.ker) (ρ : Y →L[ℝ] A.range),
      (∀ k : A.ker, κ k.val = k) ∧ (∀ z : A.range, ρ z.val = z) ∧
      (let Ψ := fun z : E × P => ((κ z.1, ρ (H z)), z.2)
       ∃ e : OpenPartialHomeomorph (E × P) ((A.ker × A.range) × P),
         (∀ z, e z = Ψ z) ∧ x ∈ e.source ∧ ContDiffAt ℝ 1 e.symm (e x) ∧
         ∀ D : Set (E × P), D ∈ 𝓝 x →
           ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ D ∩ e.source ∧
             ∀ K : Set P, IsCompact K →
               IsCompact {z : E × P | z ∈ Metric.closedBall x r ∧ z.2 ∈ K ∧ H z = 0}) := by
  intro E Y P _ _ _ _ _ _ _ _ _ H x hx hd A hFred
  obtain ⟨κ, hκ⟩ := hFred.closedComplemented_ker
  obtain ⟨ρ, hρ⟩ := hFred.closedComplemented_range
  refine ⟨κ, ρ, hκ, hρ, ?_⟩
  intro Ψ
  let D := fderiv ℝ H x
  have hD : HasFDerivAt H D x := (hd.differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨T, hT⟩ := coordinateDerivative H x A hFred κ ρ hκ hρ D hD (fun _ => rfl)
  have hΨ : ContDiffAt ℝ 1 Ψ x := by
    have hk : ContDiffAt ℝ 1 (fun z : E × P => κ z.1) x :=
      (κ.comp (ContinuousLinearMap.fst ℝ E P)).contDiff.contDiffAt
    have hp : ContDiffAt ℝ 1 (fun z => ρ (H z)) x :=
      ρ.contDiff.contDiffAt.comp x hd
    exact (hk.prodMk hp).prodMk (ContinuousLinearMap.snd ℝ E P).contDiff.contDiffAt
  have hcoord : HasFDerivAt Ψ T.toContinuousLinearMap x := hT
  let e := hΨ.toOpenPartialHomeomorph Ψ (f' := T) hcoord one_ne_zero
  have hs : x ∈ e.source :=
    hΨ.mem_toOpenPartialHomeomorph_source (f' := T) hcoord one_ne_zero
  have hi : ContDiffAt ℝ 1 e.symm (e x) :=
    hΨ.to_localInverse (f' := T) hcoord one_ne_zero
  let _ : FiniteDimensional ℝ A.ker := hFred.finite_ker
  exact ⟨e, fun _ => rfl, hs, hi,
    shrinkCoordinateBall H x hx hd A κ ρ e (fun _ => rfl) hs⟩

private theorem checkedExpected :
  ∀ (E : Type u) (Y : Type v) (P : Type w)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
      (H : E × P → Y) (x : E × P),
    H x = 0 → ContDiffAt ℝ 1 H x →
    let A := (fderiv ℝ H x).comp (ContinuousLinearMap.inl ℝ E P)
    A.IsFredholm →
    ∃ (κ : E →L[ℝ] A.ker) (ρ : Y →L[ℝ] A.range),
      (∀ k : A.ker, κ k.val = k) ∧ (∀ z : A.range, ρ z.val = z) ∧
      (let Ψ := fun z : E × P => ((κ z.1, ρ (H z)), z.2)
       ∃ e : OpenPartialHomeomorph (E × P) ((A.ker × A.range) × P),
         (∀ z, e z = Ψ z) ∧ x ∈ e.source ∧ ContDiffAt ℝ 1 e.symm (e x) ∧
         ∀ D : Set (E × P), D ∈ 𝓝 x →
           ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ D ∩ e.source ∧
             ∀ K : Set P, IsCompact K →
               IsCompact {z : E × P | z ∈ Metric.closedBall x r ∧ z.2 ∈ K ∧ H z = 0}) := the_fredholm_coordinates_compactify_only_the_chosen_perturbation_sequence.{u,v,w}

end KnotHolonomy.ProofExecution20261113.OriginalTheFredholmCoordinatesCompactifyOnlyTheChosenPerturbationSequence
