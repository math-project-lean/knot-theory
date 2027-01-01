import ModelRow
import JoinEvolution
import SingleEvolution
import SingleReturn

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

open Filter
open Topology
open Set
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace Knot036.Chart
open ShortIndex

variable {σ τ : Type*} [AddCommGroup σ] [Module ℝ σ] [AddCommGroup τ] [Module ℝ τ]
  (P : Excision.Piece σ τ) (I : Type*) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  (A : I → ModelRow P) (q : ∀ i, RowTests P (A i))
local notation "ν" => (Measure.count : Measure I).prod (volume : Measure Plane)
local notation "J" => join_rows I (volume : Measure Plane)

def integralTrace (t : ℝ) : ℝ :=
  ∑ i, ((∫ y, (q i).d t y) - ∫ y, (q i).d' t y)

theorem integral_index
    (hd : DenseRange (fun x => P.J (P.src x)))
    (j : P.H →ₗᵢ[ℝ] Lp ℝ 2 (ν)) (k : P.Y →ₗᵢ[ℝ] Lp ℝ 2 (ν))
    (hj : ∀ x, (fun p => j (P.J (P.src x)) p) =ᵐ[ν]
      (fun p => rowRead (A p.1).f (A p.1).b (A p.1).k x p.2))
    (hk : ∀ x, (fun p => k (P.tgt x) p) =ᵐ[ν]
      (fun p => rowRead (A p.1).g (A p.1).b (A p.1).k x p.2)) :
    P.D.IsFredholm ∧ IsCompactOperator P.J ∧ Function.Injective P.J ∧
      Tendsto (integralTrace P I A q) (𝓝[>] (0:ℝ)) (𝓝 (P.D.index : ℝ)) := by
  let u := fun i => (q i).u
  let l := fun i => (q i).l
  let r := fun i => (q i).r
  let c := fun i => (q i).c
  let v := fun i => (q i).v
  let m := fun i => (q i).m
  let w := fun i => (q i).w
  let e := fun i => (q i).e
  let d := fun i => (q i).d
  let d' := fun i => (q i).d'
  have ev (i : I) := (q i).tests.1.evolve (A i).source (A i).T (A i).localPair.boundT
  have ev' (i : I) := (q i).tests.2.evolve (A i).target (A i).S (A i).localPair.boundS
  choose M hM using ev
  choose M' hM' using ev'
  let L := max (∑ i, M i) (∑ i, M' i)
  obtain ⟨hu,hc,hc'⟩ := join_evolution I (fun x => P.J (P.src x))
    (fun i => rowRead (A i).f (A i).b (A i).k) u l r c M j hj hM L (le_max_left _ _)
  obtain ⟨hv,he,he'⟩ := join_evolution I P.tgt
    (fun i => rowRead (A i).g (A i).b (A i).k) v m w e M' k hk hM' L (le_max_right _ _)
  have hRep : in_coordinates P (J u) (J l) (J c) (J v) (J m) (J e) := by
    intro t p
    exact (q p.1).represented t p.2
  let D : ∀ i, ReturnValue (u i) (r i) (1/2) (d i) :=
    fun i => Classical.choice ((q i).tests.1.return_value (A i).source hd)
  let E : ∀ i, ReturnValue (v i) (w i) (1/2) (d' i) :=
    fun i => Classical.choice ((q i).tests.2.return_value (A i).target P.target_dense)
  let t := fun s : ℝ => if 0 < s then min (s/2) (1/2) else 1/2
  have hPos (s : ℝ) : t s ∈ Ioc 0 (1/2:ℝ) := by
    dsimp [t]
    split
    · exact ⟨lt_min (by positivity) (by norm_num), min_le_right _ _⟩
    · exact ⟨by norm_num,le_rfl⟩
  have hsmall : ∀ᶠ s in 𝓝[>] (0:ℝ), t s = s/2 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with s hs hs'
    change 0 < s at hs
    change s < 1 at hs'
    simp only [t,if_pos hs,min_eq_left (div_le_div_of_nonneg_right hs'.le (by norm_num : 0 ≤ (2:ℝ)))]
  have hlim : Tendsto t (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have ht : Tendsto (fun s : ℝ => s/2) (𝓝[>] 0) (𝓝 (0/2)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).div_const _
    rw [zero_div] at ht
    exact ht.congr' (hsmall.mono fun _ e => e.symm)
  obtain ⟨hF,hK,hj',hT⟩ := coordinate_index P (J u) (J l) (J c) (J v) (J m) (J e)
    hd hRep hc he hu hv hc' he' (join_return I u r d D) (join_return I v w d' E)
    hPos hlim
  refine ⟨hF,hK,hj',hT.congr' ?_⟩
  filter_upwards [hsmall] with s hs
  rw [join_trace I u r d D (t s) (hPos s),join_trace I v w d' E (t s) (hPos s),
    ← Finset.sum_sub_distrib,hs,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

#print axioms integralTrace
#print axioms integral_index
end Knot036.Chart
end
