import KnotHolonomy.Dots.Development.RepresentationDeformation.AdjointRepresentation

/-!
# Actual representation curves give adjoint group one-cocycles

The velocity is the actual right logarithmic derivative of each matrix-valued
group evaluation. The cocycle equation follows from differentiating the actual
homomorphism identity. Mathlib's existing cocycle and H1 objects are used.
No assertion that an arbitrary cocycle integrates to a curve is made.
-/

noncomputable section
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.RepresentationDeformation

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

variable {G : Type} [Group G]

/-- Differentiate the actual representation identity, in the fixed matrix norm. -/
theorem representation_deriv_mul (ρ : ℝ → (G →* SU2)) (t : ℝ)
    (hρ : ∀ g, DifferentiableAt ℝ (fun s => (ρ s g : Matrix2)) t) (g h : G) :
    deriv (fun s => (ρ s (g * h) : Matrix2)) t =
      deriv (fun s => (ρ s g : Matrix2)) t * (ρ t h : Matrix2) +
        (ρ t g : Matrix2) * deriv (fun s => (ρ s h : Matrix2)) t := by
  have hp := matrix_hasDerivAt_mul (hρ g).hasDerivAt (hρ h).hasDerivAt
  have heq : (fun s => (ρ s (g * h) : Matrix2)) =
      fun s => (ρ s g : Matrix2) * (ρ s h : Matrix2) := by
    funext s
    exact congrArg (fun U : SU2 => (U : Matrix2)) ((ρ s).map_mul g h)
  rw [← heq] at hp
  exact hp.deriv

/-- Actual right logarithmic velocity, with su2 membership proved from SU2 tangency. -/
def representationVelocity (ρ : ℝ → (G →* SU2)) (t : ℝ)
    (hρ : ∀ g, DifferentiableAt ℝ (fun s => (ρ s g : Matrix2)) t) (g : G) : su2 :=
  ⟨deriv (fun s => (ρ s g : Matrix2)) t * ((ρ t g)⁻¹ : SU2),
    su2_curve_logDerivative_mem (fun s => ρ s g) (hρ g).hasDerivAt⟩

@[simp] theorem representationVelocity_apply (ρ : ℝ → (G →* SU2)) (t : ℝ)
    (hρ : ∀ g, DifferentiableAt ℝ (fun s => (ρ s g : Matrix2)) t) (g : G) :
    (representationVelocity ρ t hρ g : Matrix2) =
      deriv (fun s => (ρ s g : Matrix2)) t * ((ρ t g)⁻¹ : SU2) := rfl

/-- The actual product derivative yields τ(gh)=τ(g)+Ad(ρ(g))τ(h). -/
theorem representationVelocity_mul (ρ : ℝ → (G →* SU2)) (t : ℝ)
    (hρ : ∀ g, DifferentiableAt ℝ (fun s => (ρ s g : Matrix2)) t) (g h : G) :
    representationVelocity ρ t hρ (g * h) = representationVelocity ρ t hρ g +
      adjointLinear (ρ t g) (representationVelocity ρ t hρ h) := by
  apply Subtype.ext
  change deriv (fun s => (ρ s (g * h) : Matrix2)) t * ((ρ t (g * h))⁻¹ : SU2) = _
  rw [representation_deriv_mul ρ t hρ g h, (ρ t).map_mul, mul_inv_rev]
  have hinv : (ρ t h : Matrix2) * ((ρ t h)⁻¹ : SU2) = 1 := by
    change ((ρ t h * (ρ t h)⁻¹ : SU2) : Matrix2) = 1
    simp
  have hcancel (B : Matrix2) : (ρ t h : Matrix2) * (((ρ t h)⁻¹ : SU2) * B) = B := by
    rw [← mul_assoc, hinv, one_mul]
  simp only [Submonoid.coe_mul, add_mul, mul_assoc, hcancel,
    representationVelocity, adjointLinear, LinearMap.coe_mk, AddHom.coe_mk]
  rfl

/-- The actual velocity belongs to Mathlib's existing Z¹, not a replacement predicate. -/
def representationCocycle (ρ : ℝ → (G →* SU2)) (t : ℝ)
    (hρ : ∀ g, DifferentiableAt ℝ (fun s => (ρ s g : Matrix2)) t) :
    groupCohomology.cocycles₁ (adjointRep (ρ t)) := by
  refine ⟨representationVelocity ρ t hρ, ?_⟩
  apply (groupCohomology.mem_cocycles₁_iff _).mpr
  intro g h
  change representationVelocity ρ t hρ (g * h) =
    adjointLinear (ρ t g) (representationVelocity ρ t hρ h) + representationVelocity ρ t hρ g
  rw [add_comm]
  exact representationVelocity_mul ρ t hρ g h

@[simp] theorem representationCocycle_apply (ρ : ℝ → (G →* SU2)) (t : ℝ)
    (hρ : ∀ g, DifferentiableAt ℝ (fun s => (ρ s g : Matrix2)) t) (g : G) :
    representationCocycle ρ t hρ g = representationVelocity ρ t hρ g := rfl

/-- The resulting class in actual ordinary group H¹. This is not yet parabolic H¹,
de Rham H¹, a local-slice tangent space, or a Hessian kernel. -/
def representationClass (ρ : ℝ → (G →* SU2)) (t : ℝ)
    (hρ : ∀ g, DifferentiableAt ℝ (fun s => (ρ s g : Matrix2)) t) :
    groupCohomology.H1 (adjointRep (ρ t)) :=
  groupCohomology.H1π (adjointRep (ρ t)) (representationCocycle ρ t hρ)

@[simp] theorem representationVelocity_one (ρ : ℝ → (G →* SU2)) (t : ℝ)
    (hρ : ∀ g, DifferentiableAt ℝ (fun s => (ρ s g : Matrix2)) t) :
    representationVelocity ρ t hρ 1 = 0 :=
  groupCohomology.cocycles₁_map_one (representationCocycle ρ t hρ)

theorem representationVelocity_inv (ρ : ℝ → (G →* SU2)) (t : ℝ)
    (hρ : ∀ g, DifferentiableAt ℝ (fun s => (ρ s g : Matrix2)) t) (g : G) :
    representationVelocity ρ t hρ g⁻¹ =
      -adjointLinear (ρ t g⁻¹) (representationVelocity ρ t hρ g) := by
  have h := groupCohomology.cocycles₁_map_inv (representationCocycle ρ t hρ) g⁻¹
  simp only [inv_inv, representationCocycle_apply] at h
  change adjointLinear (ρ t g⁻¹) (representationVelocity ρ t hρ g) =
    -representationVelocity ρ t hρ g⁻¹ at h
  have hn := congrArg Neg.neg h
  simpa only [neg_neg] using hn.symm

/-- The recursive adjoint linearization of a genuine ordered group word. -/
def wordLinearization (ρ : G →* SU2) (τ : G → su2) : List G → su2
  | [] => 0
  | g :: w => τ g + adjointLinear (ρ g) (wordLinearization ρ τ w)

theorem cocycle_wordLinearization (ρ : G →* SU2)
    (τ : groupCohomology.cocycles₁ (adjointRep ρ)) (w : List G) :
    wordLinearization ρ τ w = τ w.prod := by
  induction w with
  | nil => simpa only [wordLinearization, List.prod_nil] using
      (groupCohomology.cocycles₁_map_one τ).symm
  | cons g w ih =>
      rw [wordLinearization, ih, List.prod_cons,
        (groupCohomology.mem_cocycles₁_iff τ).mp τ.property g w.prod]
      exact add_comm _ _

/-- Every actual group relation gives its genuine linearized cocycle relation.
This proves a necessary relation; it does not claim a relation-ideal/slice converse. -/
theorem relation_wordLinearization_zero (ρ : G →* SU2)
    (τ : groupCohomology.cocycles₁ (adjointRep ρ)) (w : List G) (hw : w.prod = 1) :
    wordLinearization ρ τ w = 0 := by
  rw [cocycle_wordLinearization, hw, groupCohomology.cocycles₁_map_one]

end KnotHolonomy.Dots.Development.RepresentationDeformation
