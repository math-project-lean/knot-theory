import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification
import KnotHolonomy.ProofExecution20261113.AdjointUnitaryConjugation
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.FullContracts20261013.CobordismPerturbations (ConnectionCore coreConnection)
open B2853ActualLoopImageCutoffs
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open private coreConnection_apply from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
open private matrixToModel matrix_matrixToModel from
  KnotHolonomy.ProofExecution20261113.AdjointModelIdentification
set_option synthInstance.maxHeartbeats 1500000
set_option maxRecDepth 53000
set_option maxHeartbeats 42000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualNormalizedLoopColumnsReadTheSameReferenceAndEveryCoreIncrement

universe u

section

variable {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}

/-- The point is taken from the entire time interval of an actual loop.
No regularity of the image as a submanifold is needed for the two cutoffs. -/
private theorem loop_point_columns
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (q : P S) (hq : q ∈ originalWholeLoopImage S X) :
    q ∈ complementFrameDomain S.bundle X.frameChart ∧
      ∃ χ : P S → ℝ,
        (∀ j, ASDConfiguration.SmoothSection S.bundle
          (cutColumn S.bundle X.frameChart χ j)) ∧
        χ =ᶠ[𝓝 q] (fun _ => 1) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let U := complementFrameDomain S.bundle X.frameChart
  have hU : IsOpen U := complementFrameDomain_open S.bundle X.frameChart
  have hqU : q ∈ U := by
    obtain ⟨i,p,hp,rfl⟩ := mem_iUnion.mp hq
    exact X.actualLoopImage_in_normalizing_chart p.1 hp.1 i p.2 hp.2
  have hsub : ({q} : Set (P S)) ⊆ U := Set.singleton_subset_iff.mpr hqU
  obtain ⟨χ,ψ,_,_,hχ,_,hχU,hψU,hOne⟩ :=
    the_whole_actual_compact_loop_image_has_two_nested_smooth_cutoffs
      S.completion {q} U isCompact_singleton hU hsub
  have hcols := original_normalized_cut_column_smooth
    S.bundle X.frameChart χ hχ hχU
  have hψq : ψ q = 1 := hOne q (Set.mem_singleton q)
  have hψsupport : q ∈ tsupport ψ :=
    subset_closure (by simp [Function.mem_support, hψq])
  have hint : q ∈ interior {y : P S | χ y = 1} := (hψU hψsupport).2
  refine ⟨hqU, χ, hcols, ?_⟩
  filter_upwards [isOpen_interior.mem_nhds hint] with p hp
  have hp' : p ∈ {y : P S | χ y = 1} := interior_subset hp
  exact hp'

open private originalFiberSmooth from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

/-- The two scalar germs identify sections on a neighborhood. Locality then
identifies the complete covariant derivatives before evaluation at a vector. -/
private theorem read_same_germ
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (q : P S) (χ θ : P S → ℝ)
    (hχ : ∀ j, ASDConfiguration.SmoothSection S.bundle
      (cutColumn S.bundle X.frameChart χ j))
    (hθ : ∀ j, ASDConfiguration.SmoothSection S.bundle
      (cutColumn S.bundle X.frameChart θ j))
    (hnear : χ =ᶠ[𝓝 q] θ) :
    letI := S.completion.ambientCharts
    ∀ v : TangentSpace (𝓡 4) q,
      cutColumnMatrix S.bundle X.frameChart χ A q v =
        cutColumnMatrix S.bundle X.frameChart θ A q v := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.completion.ambientT2
  let := originalFiberSmooth S.bundle
  let c := cutColumn S.bundle X.frameChart χ
  let d := cutColumn S.bundle X.frameChart θ
  have hgerm (j : Fin 2) : ∀ᶠ p in 𝓝 q, c j p = d j p := by
    filter_upwards [hnear] with p hp
    let ej := EuclideanSpace.basisFun (Fin 2) ℂ j
    let w := (restrictedFrame S.bundle X.frameChart p).symm ej
    change χ p • w = θ p • w
    rw [hp]
  have hD (j : Fin 2) : A.val.val (c j) q = A.val.val (d j) q :=
    A.val.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hχ j).contMDiffAt.mdifferentiableAt (by simp))
      ((hθ j).contMDiffAt.mdifferentiableAt (by simp))
      Filter.univ_mem (hgerm j)
  intro v
  ext i j
  let U := restrictedFrame S.bundle X.frameChart q
  change U (A.val.val (c j) q v) i = U (A.val.val (d j) q v) i
  rw [hD j]

/-- Fix the model element using one chosen smooth pair of columns. The
unitary and determinant identities apply at the chosen plateau, so the
inverse matrix identification can be used there once for all cutoffs. -/
private theorem common_reference
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (q : P S) (θ : P S → ℝ)
    (hθ : ∀ j, ASDConfiguration.SmoothSection S.bundle
      (cutColumn S.bundle X.frameChart θ j))
    (hθone : θ =ᶠ[𝓝 q] (fun _ => 1)) :
    letI := S.completion.ambientCharts
    ∀ v : TangentSpace (𝓡 4) q, ∃ r : ASDAdjoint.AdjointModel,
      ∀ χ : P S → ℝ,
        (∀ j, ASDConfiguration.SmoothSection S.bundle
          (cutColumn S.bundle X.frameChart χ j)) →
        χ =ᶠ[𝓝 q] (fun _ => 1) →
        cutColumnMatrix S.bundle X.frameChart χ S.reference q v =
          ASDAdjoint.modelMatrix r := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro v
  let M := cutColumnMatrix S.bundle X.frameChart θ S.reference q v
  have hM : M ∈ su2 :=
    the_actual_cut_column_matrix_is_su2_on_its_normalized_plateau
      S.bundle X.frameChart θ S.reference hθ q v hθone
  let B : su2 := ⟨M,hM⟩
  refine ⟨matrixToModel B, ?_⟩
  intro χ hχ hχone
  have hnear : χ =ᶠ[𝓝 q] θ := hχone.trans hθone.symm
  calc
    cutColumnMatrix S.bundle X.frameChart χ S.reference q v
        = M := read_same_germ S X S.reference q χ θ hχ hθ hnear v
    _ = ASDAdjoint.modelMatrix (matrixToModel B) :=
      (matrix_matrixToModel B).symm

/-- In column j the pointwise endomorphism acts on the inverse frame
image of the j-th basis vector. This fixes the order of the conjugation
and the two matrix indices. -/
private theorem native_increment_entry
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (q : P S) (χ : P S → ℝ) (hχ : χ q = 1)
    (T : ASDAdjoint.Fiber S.bundle q) (i j : Fin 2) :
    let U := restrictedFrame S.bundle X.frameChart q
    U (ASDAdjoint.AdjointFiber.toEnd _ T
      (cutColumn S.bundle X.frameChart χ j q)) i =
      ASDAdjoint.modelMatrix
        (AdjointUnitaryConjugation.adjointConjugation S.bundle q U T) i j := by
  intro U
  let e := EuclideanSpace.basisFun (Fin 2) ℂ j
  let Y := AdjointUnitaryConjugation.adjointConjugation S.bundle q U T
  have hc : cutColumn S.bundle X.frameChart χ j q = U.symm e := by
    change χ q • U.symm e = U.symm e
    rw [hχ, one_smul]
  have hEnd : ASDAdjoint.AdjointFiber.toEnd SU2Model Y =
      ASDAdjoint.conjugateInFrame S.bundle q U T :=
    congrFun
      (AdjointUnitaryConjugation.adjointConjugation_full_value S.bundle q U) T
  have he : ASDAdjoint.AdjointFiber.toEnd SU2Model Y e =
      U (ASDAdjoint.AdjointFiber.toEnd _ T (U.symm e)) := by
    rw [hEnd]
    rfl
  rw [hc]
  exact congrArg (fun z : SU2Model => z i) he.symm

/-- Evaluate the equality of the actual connection operators on the very
same two sections used to read the reference. Only the undifferentiated
increment needs the point value of the cutoff. -/
private theorem core_reading
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (q : P S) (χ : P S → ℝ) (hχ : χ q = 1)
    (a : ConnectionCore S) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (hA : A.val.val = coreConnection S a) :
    letI := S.completion.ambientCharts
    ∀ (v : TangentSpace (𝓡 4) q) (r : ASDAdjoint.AdjointModel),
      cutColumnMatrix S.bundle X.frameChart χ S.reference q v =
        ASDAdjoint.modelMatrix r →
      cutColumnMatrix S.bundle X.frameChart χ A q v =
        ASDAdjoint.modelMatrix
          (r + AdjointUnitaryConjugation.adjointConjugation S.bundle q
            (restrictedFrame S.bundle X.frameChart q) (a.val.val q ![v])) := by
  let := S.completion.ambientCharts
  intro v r href
  let U := restrictedFrame S.bundle X.frameChart q
  let T : ASDAdjoint.Fiber S.bundle q := a.val.val q ![v]
  let Y := AdjointUnitaryConjugation.adjointConjugation S.bundle q U T
  let c := cutColumn S.bundle X.frameChart χ
  have hconn (j : Fin 2) :
      A.val.val (c j) q v =
        S.reference.val.val (c j) q v +
          ASDAdjoint.AdjointFiber.toEnd _ T (c j q) := by
    rw [hA]
    exact coreConnection_apply S a (c j) q v
  have hbase (i j : Fin 2) :
      U (S.reference.val.val (c j) q v) i = ASDAdjoint.modelMatrix r i j :=
    congrArg (fun M : Matrix2 => M i j) href
  have hinc (i j : Fin 2) :
      U (ASDAdjoint.AdjointFiber.toEnd _ T (c j q)) i =
        ASDAdjoint.modelMatrix Y i j :=
    native_increment_entry S X q χ hχ T i j
  have hsum (i j : Fin 2) :
      ASDAdjoint.modelMatrix (r + Y) i j =
        ASDAdjoint.modelMatrix r i j + ASDAdjoint.modelMatrix Y i j := by
    let e := EuclideanSpace.basisFun (Fin 2) ℂ j
    have hadd :
        ASDAdjoint.AdjointFiber.toEnd SU2Model (r + Y) =
          ASDAdjoint.AdjointFiber.toEnd SU2Model r +
            ASDAdjoint.AdjointFiber.toEnd SU2Model Y := rfl
    change ASDAdjoint.AdjointFiber.toEnd SU2Model (r + Y) e i =
      ASDAdjoint.AdjointFiber.toEnd SU2Model r e i +
        ASDAdjoint.AdjointFiber.toEnd SU2Model Y e i
    rw [hadd]
    rfl
  have hread (i j : Fin 2) :
      U (A.val.val (c j) q v) i =
        U (S.reference.val.val (c j) q v) i +
          U (ASDAdjoint.AdjointFiber.toEnd _ T (c j q)) i := by
    rw [hconn j, map_add]
    rfl
  ext i j
  calc
    cutColumnMatrix S.bundle X.frameChart χ A q v i j
        = U (A.val.val (c j) q v) i := rfl
    _ = U (S.reference.val.val (c j) q v) i +
          U (ASDAdjoint.AdjointFiber.toEnd _ T (c j q)) i := hread i j
    _ = ASDAdjoint.modelMatrix r i j + ASDAdjoint.modelMatrix Y i j := by
          rw [hbase i j, hinc i j]
    _ = ASDAdjoint.modelMatrix (r + Y) i j := (hsum i j).symm

end

theorem at_every_loop_point_the_original_reference_and_each_actual_core_share_one_cutoff_independent_matrix_reading :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let R := restrictedFrame E X.frameChart
    let good := fun (q : P S) (χ : P S → ℝ) =>
      (∀ j, ASDConfiguration.SmoothSection E (cutColumn E X.frameChart χ j)) ∧
      χ =ᶠ[𝓝 q] (fun _ => 1)
    ∀ q ∈ originalWholeLoopImage S X,
      q ∈ complementFrameDomain E X.frameChart ∧ (∃ χ, good q χ) ∧
      ∀ v : TangentSpace (𝓡 4) q, ∃ r : ASDAdjoint.AdjointModel,
        ∀ χ, good q χ →
          cutColumnMatrix E X.frameChart χ S.reference q v = ASDAdjoint.modelMatrix r ∧
          ∀ (a : ConnectionCore S) (A : ASDConfiguration.SmoothSU2Connection E),
            A.val.val = coreConnection S a →
            cutColumnMatrix E X.frameChart χ A q v =
              ASDAdjoint.modelMatrix (r + AdjointUnitaryConjugation.adjointConjugation E q (R q)
                (a.val.val q ![v])) := by
  intro Knot disk ν omega S X
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro E R good q hq
  obtain ⟨hdomain,θ,hcols,hθ⟩ := loop_point_columns S X q hq
  have hgood : good q θ := ⟨hcols, hθ⟩
  refine ⟨hdomain, ⟨θ, hgood⟩, ?_⟩
  intro v
  obtain ⟨r,hr⟩ := common_reference S X q θ hcols hθ v
  refine ⟨r, ?_⟩
  intro χ hχ
  have href : cutColumnMatrix E X.frameChart χ S.reference q v =
      ASDAdjoint.modelMatrix r :=
    hr χ hχ.1 hχ.2
  refine ⟨href, ?_⟩
  intro a A hA
  have hpoint : χ q = 1 := hχ.2.self_of_nhds
  exact core_reading S X q χ hpoint a A hA v r href

end KnotHolonomy.ProofExecution20261113.OriginalTheActualNormalizedLoopColumnsReadTheSameReferenceAndEveryCoreIncrement
