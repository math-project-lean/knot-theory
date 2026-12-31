import KnotHolonomy.Unknotting.DiagramEquivalence.PlanarLift
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# Actual spatial transport through critical planar slices

An arbitrary actual plane diffeomorphism lifts to a height-preserving spatial
diffeomorphism. Actual spatial embeddings therefore remain embeddings under
this lift and source reparametrization, including when their planar projections
are critical. This construction makes no ambient-isotopy or knot-type claim.
-/

noncomputable section
open Set Function Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.SpatialMotionTransport
open PlanarLift

abbrev CircleDiffeomorphism := Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle

/-- Apply an actual plane diffeomorphism to the first two spatial coordinates,
retaining the actual height literally. -/
def liftMap (Q : Plane ≃ₘ[ℝ] Plane) (z : Space) : Space :=
  ![Q (projection z) 0,Q (projection z) 1,z 2]

@[simp] theorem projection_liftMap (Q : Plane ≃ₘ[ℝ] Plane) (z : Space) :
    projection (liftMap Q z) = Q (projection z) := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem liftMap_height (Q : Plane ≃ₘ[ℝ] Plane) (z : Space) :
    liftMap Q z 2 = z 2 := rfl

theorem liftMap_inverse (Q : Plane ≃ₘ[ℝ] Plane) (z : Space) :
    liftMap Q.symm (liftMap Q z) = z := by
  ext i
  fin_cases i
  · change Q.symm (projection (liftMap Q z)) 0 = z 0
    rw [projection_liftMap,Q.symm_apply_apply]
    rfl
  · change Q.symm (projection (liftMap Q z)) 1 = z 1
    rw [projection_liftMap,Q.symm_apply_apply]
    rfl
  · rfl

theorem liftMap_contDiff (Q : Plane ≃ₘ[ℝ] Plane) : ContDiff ℝ ∞ (liftMap Q) := by
  have h : ContDiff ℝ ∞ (fun z : Space => Q (projection z)) := Q.contDiff.comp projection.contDiff
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (contDiff_pi.mp h) 0
  · exact (contDiff_pi.mp h) 1
  · change ContDiff ℝ ∞ (fun z : Space => z 2)
    fun_prop

/-- The actual space diffeomorphism, with the explicit actual inverse using
Q.symm. No assumption on planar projection regularity or orientation is used. -/
def liftPlaneDiffeomorph (Q : Plane ≃ₘ[ℝ] Plane) : Space ≃ₘ[ℝ] Space where
  toFun := liftMap Q
  invFun := liftMap Q.symm
  left_inv := liftMap_inverse Q
  right_inv := liftMap_inverse Q.symm
  contMDiff_toFun := (liftMap_contDiff Q).contMDiff
  contMDiff_invFun := (liftMap_contDiff Q.symm).contMDiff

@[simp] theorem liftPlaneDiffeomorph_apply (Q : Plane ≃ₘ[ℝ] Plane) (z : Space) :
    liftPlaneDiffeomorph Q z = ![Q (projection z) 0,Q (projection z) 1,z 2] := rfl

@[simp] theorem liftPlaneDiffeomorph_symm_apply (Q : Plane ≃ₘ[ℝ] Plane) (z : Space) :
    (liftPlaneDiffeomorph Q).symm z = ![Q.symm (projection z) 0,Q.symm (projection z) 1,z 2] := rfl

/-- The actual transported spatial curve, including at planar critical times. -/
def transport (f : Circle → Space) (ρ : CircleDiffeomorphism) (Q : Plane ≃ₘ[ℝ] Plane)
    (x : Circle) : Space := liftPlaneDiffeomorph Q (f (ρ x))

@[simp] theorem transport_projection (f : Circle → Space) (ρ : CircleDiffeomorphism)
    (Q : Plane ≃ₘ[ℝ] Plane) (x : Circle) :
    projection (transport f ρ Q x) = Q (projection (f (ρ x))) := projection_liftMap Q _

@[simp] theorem transport_height (f : Circle → Space) (ρ : CircleDiffeomorphism)
    (Q : Plane ≃ₘ[ℝ] Plane) (x : Circle) : transport f ρ Q x 2 = f (ρ x) 2 := rfl

/-- Composition with the actual source and target diffeomorphisms transports
an actual spatial smooth embedding, regardless of its plane projection. -/
theorem transport_isSmoothEmbedding {f : Circle → Space}
    (hf : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ f)
    (ρ : CircleDiffeomorphism) (Q : Plane ≃ₘ[ℝ] Plane) :
    IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (transport f ρ Q) :=
  TauCeti.isSmoothEmbedding_diffeomorph_comp
    (TauCeti.isSmoothEmbedding_comp_diffeomorph ρ hf) (liftPlaneDiffeomorph Q)

/-- The transported actual embedding also has the genuine bundled embedding form. -/
def transportEmbedding (f : TauCeti.SmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ Circle Space)
    (ρ : CircleDiffeomorphism) (Q : Plane ≃ₘ[ℝ] Plane) :
    TauCeti.SmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ Circle Space :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (transport f ρ Q)
    (transport_isSmoothEmbedding f.isSmoothEmbedding ρ Q)

@[simp] theorem transportEmbedding_apply
    (f : TauCeti.SmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ Circle Space)
    (ρ : CircleDiffeomorphism) (Q : Plane ≃ₘ[ℝ] Plane) (x : Circle) :
    transportEmbedding f ρ Q x = transport f ρ Q x := rfl

/-- A joint plane family has a genuine jointly smooth spatial lift. -/
theorem liftFamily_contDiff (Q : ℝ → Plane ≃ₘ[ℝ] Plane)
    (hQ : ContDiff ℝ ∞ (fun p : ℝ × Plane => Q p.1 p.2)) :
    ContDiff ℝ ∞ (fun p : ℝ × Space => liftPlaneDiffeomorph (Q p.1) p.2) := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × Space => Q p.1 (projection p.2)) :=
    hQ.comp (contDiff_fst.prodMk (projection.contDiff.comp contDiff_snd))
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (contDiff_pi.mp h) 0
  · exact (contDiff_pi.mp h) 1
  · change ContDiff ℝ ∞ (fun p : ℝ × Space => p.2 2)
    fun_prop

/-- Joint inverse smoothness transports literally by lifting the inverse family. -/
theorem liftFamily_inverse_contDiff (Q : ℝ → Plane ≃ₘ[ℝ] Plane)
    (hQi : ContDiff ℝ ∞ (fun p : ℝ × Plane => (Q p.1).symm p.2)) :
    ContDiff ℝ ∞ (fun p : ℝ × Space => (liftPlaneDiffeomorph (Q p.1)).symm p.2) :=
  liftFamily_contDiff (fun t => (Q t).symm) hQi

/-- The actual transported spatial movie, with an actual smooth time map. -/
def transportMovie (H : ℝ × Circle → Space) (ρ : ℝ → CircleDiffeomorphism)
    (Q : ℝ → Plane ≃ₘ[ℝ] Plane) (ξ : ℝ → ℝ) (p : ℝ × Circle) : Space :=
  liftPlaneDiffeomorph (Q p.1) (H (ξ p.1,ρ p.1 p.2))

/-- Actual joint manifold smoothness requires only the actual spatial movie,
source family, plane family, and time map smoothness. -/
theorem transportMovie_contMDiff (H : ℝ × Circle → Space)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (ρ : ℝ → CircleDiffeomorphism)
    (hρ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞ (fun p : ℝ × Circle => ρ p.1 p.2))
    (Q : ℝ → Plane ≃ₘ[ℝ] Plane)
    (hQ : ContDiff ℝ ∞ (fun p : ℝ × Plane => Q p.1 p.2))
    (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ (transportMovie H ρ Q ξ) := by
  have hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞
      (fun p : ℝ × Circle => H (ξ p.1,ρ p.1 p.2)) :=
    hH.comp ((hξ.contMDiff.comp contMDiff_fst).prodMk hρ)
  exact (liftFamily_contDiff Q hQ).contMDiff.comp
    ((contMDiff_prod_module_iff (fun p : ℝ × Circle => (p.1,H (ξ p.1,ρ p.1 p.2)))).mpr
      ⟨contMDiff_fst,hb⟩)

/-- Every transported slice is an actual smooth embedding whenever the
corresponding original spatial slice is one, including critical projections. -/
theorem transportMovie_slice_isSmoothEmbedding (H : ℝ × Circle → Space)
    (ρ : ℝ → CircleDiffeomorphism) (Q : ℝ → Plane ≃ₘ[ℝ] Plane) (ξ : ℝ → ℝ) (t : ℝ)
    (hH : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => H (ξ t,x))) :
    IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => transportMovie H ρ Q ξ (t,x)) :=
  transport_isSmoothEmbedding hH (ρ t) (Q t)

@[simp] theorem transportMovie_projection (H : ℝ × Circle → Space)
    (ρ : ℝ → CircleDiffeomorphism) (Q : ℝ → Plane ≃ₘ[ℝ] Plane) (ξ : ℝ → ℝ)
    (t : ℝ) (x : Circle) :
    projection (transportMovie H ρ Q ξ (t,x)) = Q t (projection (H (ξ t,ρ t x))) :=
  projection_liftMap (Q t) _

@[simp] theorem transportMovie_height (H : ℝ × Circle → Space)
    (ρ : ℝ → CircleDiffeomorphism) (Q : ℝ → Plane ≃ₘ[ℝ] Plane) (ξ : ℝ → ℝ)
    (t : ℝ) (x : Circle) : transportMovie H ρ Q ξ (t,x) 2 = H (ξ t,ρ t x) 2 := rfl

/-- Actual inverse plane freezing also gives a jointly smooth spatial movie,
using the supplied genuine joint inverse family smoothness. -/
theorem inverseTransportMovie_contMDiff (H : ℝ × Circle → Space)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (ρ : ℝ → CircleDiffeomorphism)
    (hρ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞ (fun p : ℝ × Circle => ρ p.1 p.2))
    (Q : ℝ → Plane ≃ₘ[ℝ] Plane)
    (hQi : ContDiff ℝ ∞ (fun p : ℝ × Plane => (Q p.1).symm p.2))
    (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞
      (transportMovie H ρ (fun t => (Q t).symm) ξ) :=
  transportMovie_contMDiff H hH ρ hρ (fun t => (Q t).symm) hQi ξ hξ

end KnotHolonomy.Unknotting.DiagramEquivalence.SpatialMotionTransport


