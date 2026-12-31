import KnotHolonomy.FullContracts20261013.FloerConstruction
import KnotHolonomy.Dots.Development.GaugeGeometry.GlobalCurvatureCovariance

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

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothFlatHolonomyClassifiesGaugesWithAnyPrescribedBaseValue

theorem the_two_actual_flat_connections_have_a_unique_intertwining_gauge_at_the_prescribed_base_value_exactly_for_holonomy_conjugacy :
  ∀ (K : Representative) (A B : FlatConnection K) (b : Complement K)
      (u : SU2),
    (∀ γ : FundamentalGroup (Complement K) b,
      holonomy B b γ = u * holonomy A b γ * u⁻¹) ↔
    ∃! g : Gauge K, g.val b = u ∧ act g A.val = B.val := by
  intro K A B b u
  have transport (C : FlatConnection K) (g : Gauge K) (hg : act g A.val = C.val)
      (γ : FundamentalGroup (Complement K) b) :
      holonomy C b γ = g.val b * holonomy A b γ * (g.val b)⁻¹ :=
    complementFlatHolonomy_gauge K A.val.val A.val.property.1 A.val.property.2 A.property
      C.val.val C.val.property.1 C.val.property.2 C.property
      g.val (g.property.mdifferentiable (by simp)) (congrArg Subtype.val hg) b γ
  constructor
  · intro hconj
    let c : Gauge K := ⟨fun _ => u, contMDiff_const⟩
    let C : FlatConnection K := ⟨act c A.val, fun p =>
      (complementCurvature_manifoldGaugeTransform_eq_zero_iff K A.val.val
        A.val.property.1 A.val.property.2 c.val c.property p).2 (A.property p)⟩
    have heq : holonomy C b = holonomy B b := by
      apply MonoidHom.ext
      intro γ
      exact (transport C c rfl γ).trans (hconj γ).symm
    obtain ⟨f,⟨hf,hreg,hact⟩,huniq⟩ :=
      existsUnique_smooth_basedGauge_of_holonomy_eq K
        C.val.val C.val.property.1 C.val.property.2 C.property
        B.val.val B.val.property.1 B.val.property.2 B.property b heq
    let g : Gauge K := ⟨f,hreg⟩
    refine ⟨Gauge.mul g c,⟨?_,?_⟩,?_⟩
    · change f b * u = u
      rw [hf,one_mul]
    · rw [act_mul]
      exact Subtype.ext hact
    · rintro k ⟨hkb,hk⟩
      let v := Gauge.mul k (Gauge.inv c)
      have hvb : v.val b = 1 := by
        change k.val b * u⁻¹ = 1
        rw [hkb,mul_inv_cancel]
      have hv : act v C.val = B.val := by
        change act (Gauge.mul k (Gauge.inv c)) (act c A.val) = B.val
        rw [act_mul,act_inv,hk]
      have hvf : v.val = f := huniq v.val ⟨hvb,v.property,congrArg Subtype.val hv⟩
      apply Subtype.ext
      funext p
      change k.val p = f p * u
      rw [← hvf]
      change k.val p = k.val p * u⁻¹ * u
      rw [mul_assoc,inv_mul_cancel,mul_one]
  · rintro ⟨g,⟨hb,hg⟩,_⟩ γ
    rw [transport B g hg γ,hb]

end KnotHolonomy.ProofExecution20261113.OriginalSmoothFlatHolonomyClassifiesGaugesWithAnyPrescribedBaseValue
