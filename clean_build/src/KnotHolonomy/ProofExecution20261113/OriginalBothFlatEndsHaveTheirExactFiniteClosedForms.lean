import KnotHolonomy.ProofExecution20261113.TheOriginalConeL2ReadingHasTheExactNativeMeridionalConstraint
import KnotHolonomy.ProofExecution20261113.PhysicalUnknotFiniteEnergyClosedFormsHaveNoMeridionalObstruction
import KnotHolonomy.ProofExecution20261113.OriginalSourceNormalizationsPreserveBothPhysicalHolonomiesAndLongitudes
import KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport
import KnotHolonomy.Handoff20261011.ActualTargetBirthAbelianChamber
import KnotHolonomy.Handoff20261011.ActualTargetBirthFullCohomology
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 197000
set_option synthInstance.maxHeartbeats 8200000
set_option synthInstance.maxSize 8800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1660000000
open Set Function MeasureTheory Manifold Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open RepresentationDeformation SingularAnalysis SingularAnalysis.FixedCone SphereIntegration
open SingularAnalysis.SU2HilbertTrace FixedConeBridge FixedConeFamilyBridge
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family KnotHolonomy.Handoff20261011
open CanonicalCollarMeridian BirthOriginalCompactPhysicalCore
open BirthMeridionalCohomology ActualTargetBirthInputs TargetConvention
open KnotHolonomy.ProofExecution20261021
open SourceActualGeometryBindings SourceCanonicalHolonomyReadback
open SourceOriginalCollarGaugeNormalization
open KnotHolonomy.ProofExecution20261113
open TheOriginalConeL2ReadingHasTheExactNativeMeridionalConstraint
open PhysicalUnknotFiniteEnergyClosedFormsHaveNoMeridionalObstruction
open OriginalSourceNormalizationsPreserveBothPhysicalHolonomiesAndLongitudes
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.Dots.Interface
open SourceOriginalRepresentationComparison

namespace KnotHolonomy.ProofExecution20261113.OriginalBothFlatEndsHaveTheirExactFiniteClosedForms

private def finiteReading (K : Representative) (ν : ℕ) (α : ComplementOriginalSmoothOneForms K) :=
  let β := (originalPhysicalExtended K α).2
  let read := fun p : Complement K =>
    (WithLp.toLp 2 (fun i => β p (patchedConeFrame K (ν : ℝ) 1 p i)) :
      PiLp 2 (fun _ : Fin 3 => HilbertSU2))
  MemLp read 2 (patchedConeMeasure K (ν : ℝ))

private theorem finiteReading_of_bound (K : Representative) (ν : ℕ) (hν : 0 < (ν : ℝ))
    (α : ComplementOriginalSmoothOneForms K) (B : ℝ)
    (hB : ∀ p : Complement K,
       ‖(WithLp.toLp 2 (fun i => (originalPhysicalExtended K α).2 p
         (patchedConeFrame K (ν : ℝ) 1 p i)) :
           PiLp 2 (fun _ : Fin 3 => HilbertSU2))‖ ≤ B) :
    finiteReading K ν α := by
  let _ := patchedConeMeasure_isFinite K hν
  let β := (originalPhysicalExtended K α).2
  have hc : Continuous (fun p : Complement K =>
      (WithLp.toLp 2 (fun i => β p (patchedConeFrame K (ν : ℝ) 1 p i)) :
        PiLp 2 (fun _ : Fin 3 => HilbertSU2))) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => HilbertSU2)).comp
    apply continuous_pi
    intro i
    let s := coneSmoothOneFormEvaluate K (fun p => patchedConeFrame K (ν : ℝ) 1 p i)
      (patchedConeFrame_contMDiff K hν.ne' 1 i) β
    exact ((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp s.contMDiff).continuous
  exact MemLp.of_bound hc.aestronglyMeasurable B (Filter.Eventually.of_forall hB)

private def ExactAtConnection (K : Representative) (ν : ℕ) (C : FlatConnection K) : Prop :=
  ∀ α : complementOriginalClosedOneForms K C.val.val C.val.property.1,
    finiteReading K ν α.val →
    ∃ f : ContMDiffSection (𝓡 3) su2 ∞ (Bundle.Trivial (Complement K) su2),
      complementOriginalSmoothD0 K C.val.val C.val.property.1 C.val.property.2 f = α.val

private theorem exactFromClass (K : Representative) (C : FlatConnection K)
    (b : Complement K) (paths : (x : Complement K) → Path.Homotopic.Quotient b x)
    (α : complementOriginalClosedOneForms K C.val.val C.val.property.1) :
    let ρ := holonomy C b
    let E := complementClosedReconstruction K C.val.val C.val.property.1
      C.val.property.2 C.property b paths
    let τ := complementClosedFormCocycle K b paths ρ (E.symm α)
    groupCohomology.H1π (adjointRep ρ) τ = 0 →
    ∃ f : ContMDiffSection (𝓡 3) su2 ∞ (Bundle.Trivial (Complement K) su2),
      complementOriginalSmoothD0 K C.val.val C.val.property.1 C.val.property.2 f = α.val := by
  intro ρ E τ hz
  have hzero : complementClosedFormH1 K b paths ρ (E.symm α) = 0 := hz
  have hk : E.symm α ∈ LinearMap.ker (complementClosedFormH1 K b paths ρ) :=
    LinearMap.mem_ker.mpr hzero
  have hex : E.symm α ∈ complementExactOneForms K b paths ρ :=
    (congrArg (fun S => E.symm α ∈ S) (complementClosedFormH1_ker K b paths ρ)).mp hk
  have hm : α ∈ (complementExactOneForms K b paths ρ).map E.toLinearMap :=
    ⟨E.symm α, hex, E.apply_symm_apply α⟩
  have he : (complementExactOneForms K b paths ρ).map E.toLinearMap =
      complementOriginalExactOneForms K C.val.val C.val.property.1 C.val.property.2 :=
    complementClosedReconstruction_exact_map K C.val.val C.val.property.1
      C.val.property.2 C.property b paths
  exact (congrArg (fun S => α ∈ S) he).mp hm

private theorem incoming (ν : ℕ) (hν : 0 < (ν : ℝ)) (C : FlatConnection unknotRepresentative) :
    ExactAtConnection unknotRepresentative ν C := by
  intro α hα
  let K := unknotRepresentative
  let b := canonicalBasepoint K
  let p := canonicalCollarReferencePaths K
  let β := (originalPhysicalExtended K α.val).2
  have he := physical_unknot_finite_energy_supplies_all_meridional_constraints_and_the_zero_class
    C.val C.property b p ν hν β hα α
      (fun y v => (originalPhysicalExtended_apply K α.val y v).2)
  exact exactFromClass K C b p α he.2.1

private theorem vanishSource {G H : Type} [Group G] [Group H]
    (D : SourceAdjointH1Transport.Transport G H)
    (hz : meridionalH1Image D.rhoT D.muT = ⊥) :
    meridionalH1Image D.rhoS D.muS = ⊥ :=
  D.meridionalH1_map.symm.trans
    ((congrArg (Submodule.map D.h1Equiv.toLinearMap) hz).trans
      (Submodule.map_bot D.h1Equiv.toLinearMap))

private theorem transported {G H : Type} [Group G] [Group H]
    (D : SourceAdjointH1Transport.Transport G H) (ρ : G →* SU2) (k : SU2)
    (hc : ∀ g, ρ g = k * D.rhoS g * k⁻¹)
    (hz : meridionalH1Image D.rhoT D.muT = ⊥) :
    meridionalH1Image ρ D.muS = ⊥ := by
  have he (g : G) :
      ρ g = (k * D.kappa) * D.rhoT (D.e g) * (k * D.kappa)⁻¹ := by
    rw [hc, D.conjugacy]
    simp only [mul_inv_rev, mul_assoc]
  exact vanishSource { D with rhoS := ρ, kappa := k * D.kappa, conjugacy := he } hz

private theorem zeroClass {G : Type} [Group G] (ρ : G →* SU2)
    (μ μ' : G) (hμ : μ = μ')
    (hz : meridionalH1Image ρ μ' = ⊥)
    (τ : groupCohomology.cocycles₁ (adjointRep ρ))
    (hc : τ ∈ meridionalCocycles ρ μ) :
    groupCohomology.H1π (adjointRep ρ) τ = 0 := by
  have hm : τ ∈ meridionalCocycles ρ μ' :=
    (congrArg (fun x => τ ∈ meridionalCocycles ρ x) hμ).mp hc
  have hI : groupCohomology.H1π (adjointRep ρ) τ ∈ meridionalH1Image ρ μ' :=
    ⟨⟨τ, hm⟩, rfl⟩
  exact (Submodule.mem_bot ℝ).mp (hz.le hI)

private theorem exactFromImage (K : Representative) (ν : ℕ)
    (hν : 0 < (ν : ℝ)) (C : FlatConnection K)
    (hz : meridionalH1Image (holonomy C (canonicalBasepoint K))
      (KnotExteriorPeripheralLoops.complementMeridian K) = ⊥) :
    ExactAtConnection K ν C := by
  intro α hα
  let b := canonicalBasepoint K
  let p := canonicalCollarReferencePaths K
  let ρ := holonomy C b
  let E := complementClosedReconstruction K C.val.val C.val.property.1
    C.val.property.2 C.property b p
  let τ := complementClosedFormCocycle K b p ρ (E.symm α)
  let β := (originalPhysicalExtended K α.val).2
  have hc : τ ∈ meridionalCocycles ρ (collarBasedPositiveMeridian K b p) :=
    (the_original_cone_reading_supplies_the_actual_native_l2_collar_constraint
      K C.val C.property b p ν hν β hα α
        (fun y v => (originalPhysicalExtended_apply K α.val y v).2)).2
  have he : collarBasedPositiveMeridian K b p = KnotExteriorPeripheralLoops.complementMeridian K :=
    (collarBasedPositiveMeridian_eq_basedRadialMeridian K b p).trans
      (canonicalCollarMeridian_eq_complementMeridian K)
  exact exactFromClass K C b p α
    (zeroClass ρ (collarBasedPositiveMeridian K b p)
      (KnotExteriorPeripheralLoops.complementMeridian K) he hz τ hc)

private theorem gaugeModel (K : Representative) (ν : ℕ) (hν : 0 < (ν : ℝ))
    (C J : FlatConnection K) (g : Gauge K) (hg : act g J.val = C.val)
    {H : Type} [Group H]
    (D : SourceAdjointH1Transport.Transport (KnotExteriorPeripheralLoops.ComplementGroup K) H)
    (hμ : D.muS = KnotExteriorPeripheralLoops.complementMeridian K)
    (hr : holonomy J (canonicalBasepoint K) = D.rhoS)
    (hz : meridionalH1Image D.rhoT D.muT = ⊥) :
    ExactAtConnection K ν C := by
  let b := canonicalBasepoint K
  have hc (γ : FundamentalGroup (Complement K) b) :
      holonomy C b γ = g.val b * D.rhoS γ * (g.val b)⁻¹ :=
    (complementFlatHolonomy_gauge K J.val.val J.val.property.1 J.val.property.2 J.property
      C.val.val C.val.property.1 C.val.property.2 C.property g.val
      (g.property.mdifferentiable (by simp)) (congrArg Subtype.val hg) b γ).trans
        (congrArg (fun r : FundamentalGroup (Complement K) b →* SU2 =>
          g.val b * r γ * (g.val b)⁻¹) hr)
  exact exactFromImage K ν hν C
    ((congrArg (fun x => meridionalH1Image (holonomy C b) x = ⊥) hμ).mp
      (transported D (holonomy C b) (g.val b) hc hz))

private theorem fullTargetZero (m : ℕ) (hm : 2 ≤ m) (lam : birthTargetResidueInterval m)
    (hlo : birthTargetLowerResidue m < lam.val) :
    meridionalH1Image
      (nativeTargetRepresentation m hm (HonestLift.retainedFull m hm lam)
        (retainedFull_flat m hm lam)) (targetBasedMeridian m) = ⊥ :=
  (congrArg (fun r => meridionalH1Image r (targetBasedMeridian m) = ⊥)
    (SourceCanonicalHolonomyReadback.retainedFull_holonomy m hm lam)).mpr
      (target_full_residue_native_cohomology m hm lam hlo).2.2.1

private theorem sameModel (K : Representative) (b : Complement K)
    (J R A U : FlatConnection K)
    (hj : J.val.val = R.val.val) (ha : A.val.val = U.val.val)
    (h : holonomy A b = holonomy R b) :
    holonomy J b = holonomy U b := by
  have e : J = R := Subtype.ext (Subtype.ext hj)
  have f : A = U := Subtype.ext (Subtype.ext ha)
  exact (congrArg (fun W : FlatConnection K => holonomy W b) e).trans
    (h.symm.trans (congrArg (fun W : FlatConnection K => holonomy W b) f))

private theorem outgoing (m : ℕ) (hm : 2 ≤ m) (lam : birthTargetResidueInterval m)
    (hlo : birthTargetLowerResidue m < lam.val)
    (ν : ℕ) (hν : 0 < (ν : ℝ))
    (C J : FlatConnection (OrientedDoubleTwistEmbedding.actualRepresentative m))
    (g : Gauge (OrientedDoubleTwistEmbedding.actualRepresentative m))
    (hg : act g J.val = C.val)
    (hJ : J.val.val = (referenceB m hm lam.val).form ∨
          J.val.val = (residueB m hm lam).form) :
    ExactAtConnection (OrientedDoubleTwistEmbedding.actualRepresentative m) ν C := by
  let K := OrientedDoubleTwistEmbedding.actualRepresentative m
  let b := SourceCanonicalHolonomyReadback.sourceBasepoint m
  obtain ⟨R, F, hR, hF, rest⟩ :=
    the_two_actual_based_collar_gauges_supply_flat_source_normal_forms_with_the_original_holonomies_and_longitudes
      m hm lam
  obtain ⟨A, B, _, _, hA, hB, gauges⟩ := rest.2.2.2.2.2.2.2.2
  have hAR := gauges.2.2.2.2.1
  have hBF := gauges.2.2.2.2.2
  rcases hJ with hJ | hJ
  · let D := SourceAdjointH1Transport.nativeTransport m hm (HonestLift.retainedReference m hm lam)
      (retainedReference_flat m hm lam)
    let AR := actualReference m hm lam
    let A' : FlatConnection K :=
      ⟨⟨AR.form, AR.mem_su2, AR.smooth⟩, actualReference_flat m hm lam⟩
    have hh : holonomy J b = D.rhoS :=
      sameModel K b J R A A' (hJ.trans hR.symm) hA hAR
    exact gaugeModel K ν hν C J g hg D rfl hh
      (target_reference_full_chamber_native_cohomology m hm lam.val hlo lam.property.2).2.1
  · let D := SourceAdjointH1Transport.nativeTransport m hm (HonestLift.retainedFull m hm lam)
      (retainedFull_flat m hm lam)
    let AF := actualFull m hm lam
    let B' : FlatConnection K := ⟨⟨AF.form, AF.mem_su2, AF.smooth⟩, actualFull_flat m hm lam⟩
    have hh : holonomy J b = D.rhoS :=
      sameModel K b J F B B' (hJ.trans hF.symm) hB hBF
    exact gaugeModel K ν hν C J g hg D rfl hh
      (fullTargetZero m hm lam hlo)

theorem both_flat_ends_have_their_exact_finite_closed_forms :
  ∀ (m : ℕ) (hm : 2 ≤ m) (lam : birthTargetResidueInterval m),
    birthTargetLowerResidue m < lam.val →
    ∀ ν : ℕ, 0 < (ν : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∀ Bout F₀ : FlatConnection K,
    Bout.val.val = (referenceB m hm lam.val).form →
    F₀.val.val = (residueB m hm lam).form →
    (∀ A : FlatConnection K,
      MemLp (fun p => formRows ν A.val p - formRows ν Bout.val p) 2
        (patchedConeMeasure K (ν : ℝ)) →
      ∃ (J : FlatConnection K) (g : Gauge K),
        (J = Bout ∨ J = F₀) ∧ act g J.val = A.val) →
    let read := fun (L : Representative) (α : ComplementOriginalSmoothOneForms L)
        (p : Complement L) =>
      (WithLp.toLp 2 (fun i => (originalPhysicalExtended L α).2 p
        (patchedConeFrame L (ν : ℝ) 1 p i)) : PiLp 2 (fun _ : Fin 3 => HilbertSU2))
    let finiteRead := fun (L : Representative) (α : ComplementOriginalSmoothOneForms L) =>
      MemLp (read L α) 2 (patchedConeMeasure L (ν : ℝ))
    let ExactOnEnd := fun (L : Representative) (C : FlatConnection L) =>
      ∀ α : complementOriginalClosedOneForms L C.val.val C.val.property.1,
        finiteRead L α.val →
        ∃ f : ContMDiffSection (𝓡 3) su2 ∞ (Bundle.Trivial (Complement L) su2),
          complementOriginalSmoothD0 L C.val.val C.val.property.1 C.val.property.2 f = α.val
    let boundedExact := fun (L : Representative) (C : FlatConnection L) =>
      ∀ (α : complementOriginalClosedOneForms L C.val.val C.val.property.1) (B : ℝ),
        (∀ p : Complement L, ‖read L α.val p‖ ≤ B) →
        ∃ f : ContMDiffSection (𝓡 3) su2 ∞ (Bundle.Trivial (Complement L) su2),
          complementOriginalSmoothD0 L C.val.val C.val.property.1 C.val.property.2 f = α.val
    (∀ C : FlatConnection unknotRepresentative,
      ExactOnEnd unknotRepresentative C ∧ boundedExact unknotRepresentative C) ∧
    (∀ C : FlatConnection K,
      MemLp (fun p => formRows ν C.val p - formRows ν Bout.val p) 2
        (patchedConeMeasure K (ν : ℝ)) →
      ExactOnEnd K C ∧ boundedExact K C) := by
  intro m hm lam hlo ν hν K Bout F₀ hR hF classify read finite exactEnd bounded
  have both (L : Representative) (C : FlatConnection L) (h : exactEnd L C) :
      exactEnd L C ∧ bounded L C :=
    ⟨h, fun α B hB => h α (finiteReading_of_bound L ν hν α.val B hB)⟩
  constructor
  · intro C
    exact both _ C (incoming ν hν C)
  · intro C hC
    obtain ⟨J, g, hJ, hg⟩ := classify C hC
    have hnorm : J.val.val = (referenceB m hm lam.val).form ∨
        J.val.val = (residueB m hm lam).form :=
      hJ.imp
        (fun e => (congrArg (fun U : FlatConnection K => U.val.val) e).trans hR)
        (fun e => (congrArg (fun U : FlatConnection K => U.val.val) e).trans hF)
    exact both K C (outgoing m hm lam hlo ν hν C J g hg hnorm)

private theorem checkedExpected :
  ∀ (m : ℕ) (hm : 2 ≤ m) (lam : birthTargetResidueInterval m),
    birthTargetLowerResidue m < lam.val →
    ∀ ν : ℕ, 0 < (ν : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∀ Bout F₀ : FlatConnection K,
    Bout.val.val = (referenceB m hm lam.val).form →
    F₀.val.val = (residueB m hm lam).form →
    (∀ A : FlatConnection K,
      MemLp (fun p => formRows ν A.val p - formRows ν Bout.val p) 2
        (patchedConeMeasure K (ν : ℝ)) →
      ∃ (J : FlatConnection K) (g : Gauge K),
        (J = Bout ∨ J = F₀) ∧ act g J.val = A.val) →
    let read := fun (L : Representative) (α : ComplementOriginalSmoothOneForms L)
        (p : Complement L) =>
      (WithLp.toLp 2 (fun i => (originalPhysicalExtended L α).2 p
        (patchedConeFrame L (ν : ℝ) 1 p i)) : PiLp 2 (fun _ : Fin 3 => HilbertSU2))
    let finiteRead := fun (L : Representative) (α : ComplementOriginalSmoothOneForms L) =>
      MemLp (read L α) 2 (patchedConeMeasure L (ν : ℝ))
    let ExactOnEnd := fun (L : Representative) (C : FlatConnection L) =>
      ∀ α : complementOriginalClosedOneForms L C.val.val C.val.property.1,
        finiteRead L α.val →
        ∃ f : ContMDiffSection (𝓡 3) su2 ∞ (Bundle.Trivial (Complement L) su2),
          complementOriginalSmoothD0 L C.val.val C.val.property.1 C.val.property.2 f = α.val
    let boundedExact := fun (L : Representative) (C : FlatConnection L) =>
      ∀ (α : complementOriginalClosedOneForms L C.val.val C.val.property.1) (B : ℝ),
        (∀ p : Complement L, ‖read L α.val p‖ ≤ B) →
        ∃ f : ContMDiffSection (𝓡 3) su2 ∞ (Bundle.Trivial (Complement L) su2),
          complementOriginalSmoothD0 L C.val.val C.val.property.1 C.val.property.2 f = α.val
    (∀ C : FlatConnection unknotRepresentative,
      ExactOnEnd unknotRepresentative C ∧ boundedExact unknotRepresentative C) ∧
    (∀ C : FlatConnection K,
      MemLp (fun p => formRows ν C.val p - formRows ν Bout.val p) 2
        (patchedConeMeasure K (ν : ℝ)) →
      ExactOnEnd K C ∧ boundedExact K C) := both_flat_ends_have_their_exact_finite_closed_forms

end KnotHolonomy.ProofExecution20261113.OriginalBothFlatEndsHaveTheirExactFiniteClosedForms
