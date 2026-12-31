import KnotHolonomy.ProofExecution20261113.OriginalSmoothFlatHolonomyClassifiesGaugesWithAnyPrescribedBaseValue

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open scoped _root_.Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 8192
open KnotHolonomy.ProofExecution20261113.OriginalSmoothFlatHolonomyClassifiesGaugesWithAnyPrescribedBaseValue
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs

namespace KnotHolonomy.ProofExecution20261113.OriginalUnbasedMeridionalQuotientAndTheActualFlatGaugeEquation

theorem actual_holonomy_classifies_the_unbased_quotient_and_fixes_the_full_gauge_differential :
  UnbasedHolonomyClassificationGoal ∧
    (∀ (x : TargetSpectralPoint) (A B : MeridionalFlatConnection x),
      meridionalFlatClass A = meridionalFlatClass B ↔
        ∃ u : SU2, ∀ γ : FundamentalGroup (Complement x.representative) (targetBasepoint x.m),
          holonomy B.val (targetBasepoint x.m) γ =
            u * holonomy A.val (targetBasepoint x.m) γ * u⁻¹) ∧
    ∀ (K : Representative) (A B : FlatConnection K) (b : Complement K),
      ((∃ u : SU2, ∀ γ : FundamentalGroup (Complement K) b,
        holonomy B b γ = u * holonomy A b γ * u⁻¹) ↔ GaugeEquivalent A.val B.val) ∧
      ∀ u : SU2,
        (∀ γ : FundamentalGroup (Complement K) b,
          holonomy B b γ = u * holonomy A b γ * u⁻¹) →
        ∃! g : Gauge K, g.val b = u ∧ act g A.val = B.val ∧
          ∀ (p : Complement K) (v : TangentSpace (𝓡 3) p),
            mvfderiv (𝓡 3) (fun q => (g.val q : Matrix2)) p v =
              (g.val p : Matrix2) * A.val.val p v - B.val.val p v * (g.val p : Matrix2) := by
  have hclass (K : Representative) (A B : FlatConnection K) (b : Complement K) :
      (∃ u : SU2, ∀ γ : FundamentalGroup (Complement K) b,
        holonomy B b γ = u * holonomy A b γ * u⁻¹) ↔ GaugeEquivalent A.val B.val := by
    constructor
    · rintro ⟨u,hu⟩
      obtain ⟨g,⟨_,hg⟩,_⟩ :=
        (the_two_actual_flat_connections_have_a_unique_intertwining_gauge_at_the_prescribed_base_value_exactly_for_holonomy_conjugacy
          K A B b u).mp hu
      exact ⟨g,hg⟩
    · rintro ⟨g,hg⟩
      refine ⟨g.val b,?_⟩
      intro γ
      exact complementFlatHolonomy_gauge K A.val.val A.val.property.1 A.val.property.2 A.property
        B.val.val B.val.property.1 B.val.property.2 B.property
        g.val (g.property.mdifferentiable (by simp)) (congrArg Subtype.val hg) b γ
  have hunbased : UnbasedHolonomyClassificationGoal := by
    intro x A B
    exact hclass x.representative A.val B.val (targetBasepoint x.m)
  refine ⟨hunbased,?_,?_⟩
  · intro x A B
    rw [hunbased x A B]
    change Quotient.mk (meridionalGaugeSetoid x) A = Quotient.mk (meridionalGaugeSetoid x) B ↔
      (meridionalGaugeSetoid x).r A B
    exact ⟨Quotient.exact,Quotient.sound⟩
  intro K A B b
  refine ⟨hclass K A B b,?_⟩
  intro u hu
  obtain ⟨g,⟨hb,hg⟩,huniq⟩ :=
    (the_two_actual_flat_connections_have_a_unique_intertwining_gauge_at_the_prescribed_base_value_exactly_for_holonomy_conjugacy
      K A B b u).mp hu
  refine ⟨g,⟨hb,hg,?_⟩,fun k hk => huniq k ⟨hk.1,hk.2.1⟩⟩
  intro p v
  have hi : ((g.val p)⁻¹ : SU2) * (g.val p : Matrix2) = (1 : Matrix2) := by
    change (((g.val p)⁻¹ * g.val p : SU2) : Matrix2) = 1
    simp
  have hcancel (X : Matrix2) : X * ((g.val p)⁻¹ : SU2) * (g.val p : Matrix2) = X := by
    rw [mul_assoc,hi,mul_one]
  rw [← hg,act_apply,sub_mul,hcancel,hcancel,sub_sub_cancel]

end KnotHolonomy.ProofExecution20261113.OriginalUnbasedMeridionalQuotientAndTheActualFlatGaugeEquation
