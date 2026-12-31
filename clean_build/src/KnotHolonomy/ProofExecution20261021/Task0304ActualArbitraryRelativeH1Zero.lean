import KnotHolonomy.ProofExecution20261021.Task0304ActualLocalPathReplacement
import KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair
import KnotHolonomy.ProofExecution20261021.Task0304ActualGeometricPathAvoidance
import KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv

/-!
# Actual relative H1 vanishing from the genuine punctured basis

SOURCE_ONLY: this draft has not been registered, elaborated, kernel checked,
independently reviewed, or adopted.  It uses the original universe-u integer
coefficient and the standard SSetPair cokernel complex of the literal subtype
inclusion.  No connectedness of the ambient space is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity
open scoped Simplicial Topology
open KnotHolonomy.Unknotting

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualArbitraryRelativeH1Zero

open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularTrianglePi1
open KnotHolonomy.Topology.RationalHurewicz
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv
open Task0304ActualLocalPathReplacement Task0304ActualSingularRelativePair
open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open Task0304BallSafeDependentPacket Task0304ActualGeometricPathAvoidance

variable {X : Type u} [TopologicalSpace X]

private abbrev relativeComplex (A : Set X) : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  (actualSingularPair X A).chainComplex integerCoefficient.{u}

private def relativePathOpclass {A : Set X} {a b : X} (p : Path a b) :
    integerCoefficient.{u} ⟶ (relativeComplex A).opcycles 1 :=
  pathOpclassZ p ≫ HomologicalComplex.opcyclesMap
    ((actualSingularPair X A).chainComplexπ integerCoefficient.{u}) 1

private theorem relativePathOpclass_eq {A : Set X} {a b : X} (p : Path a b) :
    relativePathOpclass (A := A) p =
      pathChainZ p ≫ ((actualSingularPair X A).chainComplexπ integerCoefficient.{u}).f 1 ≫
        (relativeComplex A).pOpcycles 1 := by
  unfold relativePathOpclass pathOpclassZ
  rw [Category.assoc, HomologicalComplex.p_opcyclesMap]

private theorem relativePathOpclass_trans {A : Set X} {a b c : X}
    (p : Path a b) (q : Path b c) :
    relativePathOpclass (A := A) (p.trans q) =
      relativePathOpclass (A := A) p + relativePathOpclass (A := A) q := by
  simp only [relativePathOpclass, pathOpclassZ_trans, Preadditive.add_comp]

private theorem relativePathOpclass_symm {A : Set X} {a b : X} (p : Path a b) :
    relativePathOpclass (A := A) p.symm = -relativePathOpclass (A := A) p := by
  simp only [relativePathOpclass, pathOpclassZ_symm, Preadditive.neg_comp]

/-- Closing by the same reverse path reduces endpoint-relative path homotopy
invariance to the already established actual based-loop prism relation. -/
private theorem pathOpclassZ_homotopic {a b : X} {p q : Path a b}
    (h : p.Homotopic q) : pathOpclassZ p = pathOpclassZ q := by
  obtain ⟨H⟩ := h
  have heq := pathOpclassZ_homotopy (H.hcomp (Path.Homotopy.refl q.symm))
  rw [pathOpclassZ_trans, pathOpclassZ_trans] at heq
  exact add_right_cancel heq

private theorem relativePathOpclass_homotopic {A : Set X} {a b : X}
    {p q : Path a b} (h : p.Homotopic q) :
    relativePathOpclass (A := A) p = relativePathOpclass (A := A) q := by
  unfold relativePathOpclass
  rw [pathOpclassZ_homotopic h]

/-- The edge of an actual A-path is killed by the actual cokernel projection. -/
private theorem relativePathOpclass_subtype {A : Set X} {a b : A} (q : Path a b) :
    relativePathOpclass (A := A) (q.map continuous_subtype_val) = 0 := by
  rw [relativePathOpclass_eq, ← pathChainZ_map (ContinuousMap.subtypeVal A) q]
  change (pathChainZ q ≫
    (SSet.chainComplexMap (actualSingularPair X A).hom integerCoefficient.{u}).f 1) ≫
      ((actualSingularPair X A).chainComplexπ integerCoefficient.{u}).f 1 ≫
        (relativeComplex A).pOpcycles 1 = 0
  have hzero := congrArg
    (fun f : (chainComplexZ ↥A).X 1 ⟶ (relativeComplex A).X 1 =>
      pathChainZ q ≫ f ≫ (relativeComplex A).pOpcycles 1)
    ((actualSingularPair X A).chainComplex_condition_f integerCoefficient.{u} 1)
  simpa only [Category.assoc, comp_zero, zero_comp] using hzero

/-- Every actual path whose two endpoints lie in A has zero relative opclass;
the path itself need not lie in A. -/
private theorem relativePathOpclass_endpoints {A : Set X}
    (hA : IsOpen A) (hB : PuncturedContractibleBasis A)
    {a b : X} (ha : a ∈ A) (hb : b ∈ A) (p : Path a b) :
    relativePathOpclass (A := A) p = 0 := by
  obtain ⟨q, hq⟩ := actual_path_replacement hA hB ha hb p
  rw [← relativePathOpclass_homotopic hq]
  exact relativePathOpclass_subtype q

/-- The genuine local geometry supplies an anchor in A joined to each x.
No global point or connected component is selected as an extra premise. -/
private theorem exists_anchor {A : Set X} (hB : PuncturedContractibleBasis A)
    (x : X) : ∃ a : A, Nonempty (Path (a : X) x) := by
  classical
  obtain ⟨U, _, hxU, _, hUc, hUp⟩ := hB x Set.univ isOpen_univ (Set.mem_univ x)
  letI : ContractibleSpace ↥U := hUc
  letI : PathConnectedSpace ↥(A ∩ U) := hUp
  let z : ↥(A ∩ U) := Classical.choice (inferInstance : Nonempty ↥(A ∩ U))
  let p : Path (⟨(z : X), z.property.2⟩ : U) ⟨x, hxU⟩ :=
    PathConnectedSpace.somePath _ _
  exact ⟨⟨(z : X), z.property.1⟩, ⟨p.map continuous_subtype_val⟩⟩

private def endpointMap {A : Set X} (anchor : X → A)
    (η : ∀ x : X, Path (anchor x : X) x) :
    (chainComplexZ X).X 0 ⟶ (relativeComplex A).opcycles 1 :=
  Limits.Sigma.desc (fun s ↦ relativePathOpclass (A := A)
    (η (decodedSimplex s (StdSimplex.single (R := ℝ) 0))))

private theorem endpointMap_ι {A : Set X} (anchor : X → A)
    (η : ∀ x : X, Path (anchor x : X) x) (s : (singularSet X) _⦋0⦌) :
    (singularSet X).ιChainComplex s ≫ endpointMap anchor η =
      relativePathOpclass (A := A)
        (η (decodedSimplex s (StdSimplex.single (R := ℝ) 0))) := by
  apply Limits.Sigma.ι_comp_desc

private theorem endpointMap_constant {A : Set X} (anchor : X → A)
    (η : ∀ x : X, Path (anchor x : X) x) (x : X) :
    (singularSet X).ιChainComplex (constantSimplex 0 x) ≫ endpointMap anchor η =
      relativePathOpclass (A := A) (η x) := by
  rw [endpointMap_ι, constantSimplex, decodedSimplex_singularSimplex]
  rfl

private theorem pathChain_endpointMap {A : Set X} (anchor : X → A)
    (η : ∀ x : X, Path (anchor x : X) x) {a b : X} (p : Path a b) :
    pathChainZ p ≫ (chainComplexZ X).d 1 0 ≫ endpointMap anchor η =
      relativePathOpclass (A := A) (η b) - relativePathOpclass (A := A) (η a) := by
  rw [← Category.assoc, pathChainZ_boundary, Preadditive.sub_comp,
    endpointMap_constant, endpointMap_constant]

private theorem endpointMap_kills_subset {A : Set X}
    (hA : IsOpen A) (hB : PuncturedContractibleBasis A) (anchor : X → A)
    (η : ∀ x : X, Path (anchor x : X) x) :
    (SSet.chainComplexMap (actualSingularPair X A).hom integerCoefficient.{u}).f 0 ≫
      endpointMap anchor η = 0 := by
  change (chainMapZ (ContinuousMap.subtypeVal A)).f 0 ≫ endpointMap anchor η = 0
  unfold chainMapZ
  apply (singularSet ↥A).chainComplex_hom_ext
  intro s
  rw [← Category.assoc, SSet.ι_chainComplexMap_f, endpointMap_ι, comp_zero]
  apply relativePathOpclass_endpoints hA hB (anchor _).property
  change (decodedSimplex s (StdSimplex.single (R := ℝ) 0) : X) ∈ A
  exact (decodedSimplex s (StdSimplex.single (R := ℝ) 0)).property

/-- Relative edge classes are exactly the signed differences of endpoint
corrections.  The sign is the original d1=target-source orientation. -/
private theorem relativePathOpclass_endpoint_difference {A : Set X}
    (hA : IsOpen A) (hB : PuncturedContractibleBasis A) (anchor : X → A)
    (η : ∀ x : X, Path (anchor x : X) x) {a b : X} (p : Path a b) :
    relativePathOpclass (A := A) p =
      relativePathOpclass (A := A) (η b) - relativePathOpclass (A := A) (η a) := by
  have hz := relativePathOpclass_endpoints hA hB
    (anchor a).property (anchor b).property ((η a).trans (p.trans (η b).symm))
  rw [relativePathOpclass_trans, relativePathOpclass_trans,
    relativePathOpclass_symm] at hz
  apply sub_eq_zero.mp
  calc
    relativePathOpclass (A := A) p -
        (relativePathOpclass (A := A) (η b) - relativePathOpclass (A := A) (η a)) =
      relativePathOpclass (A := A) (η a) +
        (relativePathOpclass (A := A) p + -relativePathOpclass (A := A) (η b)) := by abel
    _ = 0 := hz

private theorem absolute_endpoint_factorization {A : Set X}
    (hA : IsOpen A) (hB : PuncturedContractibleBasis A) (anchor : X → A)
    (η : ∀ x : X, Path (anchor x : X) x) :
    ((actualSingularPair X A).chainComplexπ integerCoefficient.{u}).f 1 ≫
        (relativeComplex A).pOpcycles 1 =
      (chainComplexZ X).d 1 0 ≫ endpointMap anchor η := by
  apply (singularSet X).chainComplex_hom_ext
  intro s
  calc
    (singularSet X).ιChainComplex s ≫
        (((actualSingularPair X A).chainComplexπ integerCoefficient.{u}).f 1 ≫
          (relativeComplex A).pOpcycles 1) =
        relativePathOpclass (A := A) (edgePath (decodedSimplex s)) := by
      rw [← pathChainZ_decodedSimplex s, relativePathOpclass_eq]
    _ = relativePathOpclass (A := A)
          (η (decodedSimplex s (StdSimplex.single (R := ℝ) 1))) -
        relativePathOpclass (A := A)
          (η (decodedSimplex s (StdSimplex.single (R := ℝ) 0))) :=
      relativePathOpclass_endpoint_difference hA hB anchor η _
    _ = (singularSet X).ιChainComplex s ≫
        ((chainComplexZ X).d 1 0 ≫ endpointMap anchor η) := by
      rw [← pathChainZ_decodedSimplex s]
      exact (pathChain_endpointMap anchor η (edgePath (decodedSimplex s))).symm

private theorem relative_h1_isZero_of_anchors {A : Set X}
    (hA : IsOpen A) (hB : PuncturedContractibleBasis A) (anchor : X → A)
    (η : ∀ x : X, Path (anchor x : X) x) :
    IsZero ((actualSingularPair X A).homology integerCoefficient.{u} 1) := by
  let P := actualSingularPair X A
  let Q := P.chainComplex integerCoefficient.{u}
  let π := P.chainComplexπ integerCoefficient.{u}
  let E := endpointMap anchor η
  let Ebar := CokernelCofork.IsColimit.desc'
    (P.isColimitCokernelCoforkChainComplexX integerCoefficient.{u} 0)
    E (endpointMap_kills_subset hA hB anchor η)
  have hEbar : π.f 0 ≫ Ebar.1 = E := Ebar.2
  have hf : Q.pOpcycles 1 = Q.d 1 0 ≫ Ebar.1 := by
    apply (cancel_epi (π.f 1)).1
    calc
      π.f 1 ≫ Q.pOpcycles 1 = (chainComplexZ X).d 1 0 ≫ E :=
        absolute_endpoint_factorization hA hB anchor η
      _ = (chainComplexZ X).d 1 0 ≫ (π.f 0 ≫ Ebar.1) := by rw [hEbar]
      _ = π.f 1 ≫ (Q.d 1 0 ≫ Ebar.1) := by
        simpa only [Category.assoc, P, Q, π, actualSingularPair, SSetPair.of,
          MorphismProperty.Arrow.mk, chainComplexZ] using
          congrArg
            (fun f : (chainComplexZ X).X 1 ⟶ Q.X 0 => f ≫ Ebar.1)
            (π.comm 1 0).symm
  have hι : Q.homologyι 1 = 0 := by
    apply (cancel_epi (Q.homologyπ 1)).1
    rw [HomologicalComplex.homology_π_ι, hf]
    simp only [← Category.assoc, HomologicalComplex.iCycles_d, zero_comp, comp_zero]
  change IsZero (Q.homology 1)
  apply (IsZero.iff_id_eq_zero _).2
  apply (cancel_mono (Q.homologyι 1)).1
  simpa using hι

/-- The standard relative integral H1 vanishes for every actual ambient space
with the genuine punctured contractible basis.  No connectedness, H1, relative
vanishing, surjectivity, or path-replacement provider is assumed. -/
theorem actual_standard_relative_h1_isZero :
    ∀ {X : Type u} [TopologicalSpace X] {A : Set X}
      (hA : IsOpen A)
      (hB : ∀ (x : X) (O : Set X), IsOpen O → x ∈ O →
        ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧
          ContractibleSpace ↥U ∧ PathConnectedSpace ↥(A ∩ U)),
      IsZero ((actualSingularPair X A).homology integerCoefficient.{u} 1) := by
  intro X _ A hA hB
  classical
  have hAnchor : ∀ x : X, ∃ a : A, Nonempty (Path (a : X) x) := exists_anchor hB
  choose anchor hp using hAnchor
  let η : ∀ x : X, Path (anchor x : X) x := fun x => Classical.choice (hp x)
  exact relative_h1_isZero_of_anchors hA hB anchor η

/-- Original-packet consumer on every actual open physical V, including empty
and disconnected V.  Closedness and whole-K normal charts are derived from the
same original packet through the canonical geometric path-avoidance module. -/
theorem ball_safe_packet_actual_open_relative_h1_isZero :
    ∀ (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
      (c : Plane ≃L[ℝ] ℂ)
      (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
      (w : ClassicalSliceWitness.{u} (targetKnot m))
      (P : BallSafeChosenPacket m hm h2 w)
      (V : Set SphereChart.E4) (hV : IsOpen V),
      IsZero ((actualSingularPair (ULift.{u} ↥V)
        (fun z : ULift.{u} ↥V => z.down.val ∉ P.K)).homology integerCoefficient.{u} 1) := by
  intro e c m hm h2 w P V hV
  have hK : IsClosed P.K := ball_safe_packet_actual_closed_K m hm h2 w P
  have hCharts := ball_safe_packet_actual_wholeK_normalCharts e m hm h2 w P
  exact actual_standard_relative_h1_isZero
    (actual_liftedComplement_isOpen P.K hK V)
    (actualPuncturedContractibleBasisA c P.K hK hCharts V hV)

end KnotHolonomy.ProofExecution20261021.Task0304ActualArbitraryRelativeH1Zero
