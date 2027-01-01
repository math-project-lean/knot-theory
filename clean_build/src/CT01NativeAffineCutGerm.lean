import CT01NativeActualPhaseAffine
import CT01NativeCirclePhaseSectors
import CT01NativeRealizedEdgeClock
noncomputable section
set_option autoImplicit false
open Set Function
open KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine
open KnotHolonomy.Topology.FiniteMultigraphRealization
open CT01NativeCirclePhaseSectors CT01NativeRealizedEdgeClock
namespace CT01NativeAffineCutGerm

/-- Restrict an exact affine family of native circle-to-edge readings to an
open angle neighborhood. The neighborhood's coordinate is the original
graph edge clock, not an assumed inverse parametrization of the boundary. -/
theorem actual_affine_cut_germ
    (P : ℝ) (hP : 0 < P) (f : C(Circle,Graph)) (p : Fin 2) (a k L U : ℝ)
    (hk : k ≠ 0) (u : unitInterval) (hu : 0 < u.val ∧ u.val < 1)
    (hL : L < a + k * u.val) (hU : a + k * u.val < U)
    (hf : ∀ v : unitInterval, f (phase P (a+k*v.val)) = edgeMap source target p v) :
    ∃ (W : Set Circle) (s : Circle → unitInterval), IsOpen W ∧ phase P (a+k*u.val) ∈ W ∧
      ContinuousOn s W ∧ (∀ z ∈ W, f z = edgeMap source target p (s z)) ∧
      ∀ z ∈ W, ∃ t, z = phase P t ∧ L < t ∧ t < U ∧ t = a + k * (s z).val := by
  let inv : ℝ → ℝ := fun t => (t-a)/k
  have ci : Continuous inv := (continuous_id.sub continuous_const).div_const k
  have inv_left (v : ℝ) : inv (a+k*v)=v := by
    unfold inv
    apply (div_eq_iff hk).2
    ring
  have inv_right (t : ℝ) : a+k*inv t=t := by
    unfold inv
    rw [mul_comm k,div_mul_cancel₀ _ hk]
    ring
  let T : Set ℝ := Ioo L U ∩ inv ⁻¹' Ioo 0 1
  let W : Set Circle := phase P '' T
  have hT : IsOpen T := isOpen_Ioo.inter (isOpen_Ioo.preimage ci)
  have hW : IsOpen W := phase_isOpenMap P hP T hT
  have hw : phase P (a+k*u.val) ∈ W := by
    refine ⟨a+k*u.val,⟨⟨hL,hU⟩,?_⟩,rfl⟩
    change inv (a+k*u.val) ∈ Ioo 0 1
    rw [inv_left]
    exact hu
  have hread (z : Circle) (hz : z ∈ W) :
      ∃ (t : ℝ) (v : unitInterval), z = phase P t ∧ L < t ∧ t < U ∧
        0 < v.val ∧ v.val < 1 ∧ t = a+k*v.val ∧ f z = edgeMap source target p v := by
    obtain ⟨t,ht,he⟩ := hz
    have ht₁ : L < t ∧ t < U := ht.1
    have ht₂ : 0 < inv t ∧ inv t < 1 := ht.2
    let v : unitInterval := ⟨inv t,ht₂.1.le,ht₂.2.le⟩
    have ee : t = a+k*v.val := (inv_right t).symm
    refine ⟨t,v,he.symm,ht₁.1,ht₁.2,ht₂.1,ht₂.2,ee,?_⟩
    exact (congrArg f (he.symm.trans (congrArg (phase P) ee))).trans (hf v)
  have hEdge (z : Circle) (hz : z ∈ W) : f z ∈ edgeOpen source target p := by
    obtain ⟨_,v,_,_,_,hv₁,hv₂,_,hh⟩ := hread z hz
    let e : InteriorParameter := ⟨v.val,hv₁,hv₂⟩
    have he : f z = interiorMap source target p e := hh
    exact he.symm ▸ (interior_mem_edgeOpen source target p p e).2 rfl
  refine ⟨W,actualClock f p,hW,hw,actualClock_continuousOn f p W hEdge,?_,?_⟩
  · intro z hz
    obtain ⟨_,v,_,_,_,hv₁,hv₂,_,hh⟩ := hread z hz
    rw [actualClock_edge f p z v ⟨hv₁,hv₂⟩ hh]
    exact hh
  · intro z hz
    obtain ⟨t,v,he,hl,hh,hv₁,hv₂,hv,hq⟩ := hread z hz
    refine ⟨t,he,hl,hh,?_⟩
    rw [actualClock_edge f p z v ⟨hv₁,hv₂⟩ hq]
    exact hv

#print axioms actual_affine_cut_germ
end CT01NativeAffineCutGerm
