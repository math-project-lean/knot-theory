import CT01ActualRetainedClockAngleSquare
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualRetainedOrderedLocalCycle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.Unknotting.KnotType
open GP031045V2 GP031047 GP031049 GP031050 GP031055 GP031058
open CT01CurrentOutgoingPhysicalProductCollar CT01CurrentOutgoingClosedMembership
open CT01CurrentLiteralSourceCircleHomeomorph CT01CurrentSurfaceCompactCoverPullback
open CT01OutgoingCutSignedClosure
attribute [local instance] quotientTopology
open CategoryTheory CategoryTheory.Limits Convexity
open scoped Simplicial BigOperators Topology
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.ContractRevision20261109.SourceSingularSquareSubdivision
open CT01ActualRetainedClockAngleSquare CT01OutgoingCutSignedClosure

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G
local notation "J" => unitInterval
local notation "Q" => unitInterval × unitInterval

def outgoingLocalMid : J := ⟨(1/2 : ℝ),by constructor <;> norm_num⟩

def outgoingPostedSquare (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) : C(Q,Y) :=
  (retainedMap x d G).comp (outgoingRetainedSquare x d G t η hη hlt)

/-- Exact punctured pair map of the literal outgoing retained physical square. -/
def outgoingRetainedPairMap (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) :
    let H := outgoingPostedSquare x d G t η hη hlt
    let p : Q := (outgoingLocalMid,outgoingLocalMid)
    (TopPair.ofSubset (X:=TopCat.of Q) ({p} : Set Q)ᶜ) ⟶
      (TopPair.ofSubset (X:=TopCat.of Y) ({H p} : Set Y)ᶜ) := by
  dsimp only
  apply TopPair.ofSubsetMap (TopCat.ofHom (outgoingPostedSquare x d G t η hη hlt))
  intro w hw hw'
  apply hw
  exact outgoingRetainedSquare_post_injective x d G t η hη hlt hw'

private def edge {X : Type} [TopologicalSpace X] (H : C(Q,X)) (a b : Q) :
    rationalCoefficient ⟶ (chainComplexQ X).X 1 :=
  (singularSet X).ιChainComplex (vertexSimplex H ![a,b])

private theorem triangle_boundary {X : Type} [TopologicalSpace X] (H : C(Q,X)) (a b c : Q) :
    (singularSet X).ιChainComplex (vertexSimplex H ![a,b,c]) ≫ (chainComplexQ X).d 2 1 =
      edge H b c - edge H a c + edge H a b := by
  rw [SSet.ιChainComplex_d]
  change (∑ i : Fin 3, (-1 : ℤ)^i.val •
    (singularSet X).ιChainComplex ((singularSet X).δ i (vertexSimplex H ![a,b,c]))) = _
  have face0 : (singularSet X).δ 0 (vertexSimplex H ![a,b,c]) = vertexSimplex H ![b,c] := by
    rw [vertexSimplex_face]; rfl
  have face1 : (singularSet X).δ 1 (vertexSimplex H ![a,b,c]) = vertexSimplex H ![a,c] := by
    rw [vertexSimplex_face]; rfl
  have face2 : (singularSet X).δ 2 (vertexSimplex H ![a,b,c]) = vertexSimplex H ![a,b] := by
    rw [vertexSimplex_face]; rfl
  rw [Fin.sum_univ_three,face0,face1,face2]
  (norm_num [edge]; abel)

private theorem ordered_boundary {X : Type} [TopologicalSpace X] (H : C(Q,X)) :
    vertexStrip H 0 1 ≫ (chainComplexQ X).d 2 1 =
      edge H (1,0) (1,1) + edge H (0,0) (1,0) -
        edge H (0,1) (1,1) - edge H (0,0) (0,1) := by
  rw [vertexStrip,Preadditive.sub_comp,triangle_boundary,triangle_boundary]
  abel

private theorem edge_projection_zero {X : Type} [TopologicalSpace X]
    (H : C(Q,X)) (a b : Q) (y : X)
    (havoid : ∀ p : StdSimplex ℝ (Fin 2), H (simplexSquare ![a,b] p) ≠ y) :
    edge H a b ≫ ((TopPair.ofSubset (X := TopCat.of X) ({y} : Set X)ᶜ).singularChainComplexπ rationalCoefficient).f 1 = 0 := by
  let W : Set X := ({y} : Set X)ᶜ
  let P : TopPair := TopPair.ofSubset (X := TopCat.of X) W
  let π := P.singularChainComplexπ rationalCoefficient
  let g := H.comp (simplexSquare ![a,b])
  have hg : ∀ p : StdSimplex ℝ (Fin 2), g p ∈ W := by
    intro p hp
    exact havoid p (Set.mem_singleton_iff.mp hp)
  let lift : C(StdSimplex ℝ (Fin 2),↥W) :=
    ⟨fun p => ⟨g p,hg p⟩,g.continuous.subtype_mk hg⟩
  let i := SSet.chainComplexMap (TopCat.toSSet.map P.map) rationalCoefficient
  have hi : i.f 1 ≫ π.f 1 = 0 := by
    change (SSet.chainComplexMap (TopCat.toSSet.map P.map) rationalCoefficient ≫ π).f 1 = 0
    rw [TopPair.chainComplexMap_comp_singularChainComplexπ]
    rfl
  have hL : (singularSet ↥W).ιChainComplex (singularSimplex lift) ≫ i.f 1 = edge H a b := by
    rw [SSet.ι_chainComplexMap_f]
    rfl
  change edge H a b ≫ π.f 1 = 0
  rw [←hL, Category.assoc,hi,comp_zero]

private theorem simplexInterval_constant (s : J) (p : StdSimplex ℝ (Fin 2)) :
    simplexInterval (fun _ : Fin 2 => s) p = s := by
  apply Subtype.ext
  change (∑ i : Fin 2,p.weights i * s.val) = s.val
  rw [←Finset.sum_mul,p.total_of_fintype,one_mul]

private theorem side_one (a b : Q) (s : J) (ha : a.1 = s) (hb : b.1 = s)
    (p : StdSimplex ℝ (Fin 2)) : (simplexSquare ![a,b] p).1 = s := by
  change simplexInterval (fun j => (![a,b] j).1) p = s
  rw [show (fun j => (![a,b] j).1) = (fun _ : Fin 2 => s) from by
    funext j; fin_cases j; exact ha; exact hb]
  exact simplexInterval_constant s p

private theorem side_two (a b : Q) (s : J) (ha : a.2 = s) (hb : b.2 = s)
    (p : StdSimplex ℝ (Fin 2)) : (simplexSquare ![a,b] p).2 = s := by
  change simplexInterval (fun j => (![a,b] j).2) p = s
  rw [show (fun j => (![a,b] j).2) = (fun _ : Fin 2 => s) from by
    funext j; fin_cases j; exact ha; exact hb]
  exact simplexInterval_constant s p

/-- The actual posted clock-first B−A strip is a two-cycle in the
literal midpoint quotient. No swap of vertices or primitive claim. -/
theorem outgoing_actual_BminusA_pointed_cycle
    (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) :
    let H := outgoingPostedSquare x d G t η hη hlt
    let q := H (outgoingLocalMid,outgoingLocalMid)
    let P := TopPair.ofSubset (X:=TopCat.of Y) ({q} : Set Y)ᶜ
    let π := P.singularChainComplexπ rationalCoefficient
    ((vertexStrip H 0 1) ≫ π.f 2) ≫ (P.singularChainComplex rationalCoefficient).d 2 1 = 0 := by
  dsimp only
  let H := outgoingPostedSquare x d G t η hη hlt
  let q := H (outgoingLocalMid,outgoingLocalMid)
  let P := TopPair.ofSubset (X:=TopCat.of Y) ({q} : Set Y)ᶜ
  let π := P.singularChainComplexπ rationalCoefficient
  have avoid (w : Q) (hw : w.1.val = 0 ∨ w.1.val = 1 ∨ w.2.val = 0 ∨ w.2.val = 1) :
      H w ≠ q := outgoingRetainedSquare_sides_avoid_midpoint x d G t η hη hlt w hw
  have h₁ := edge_projection_zero H (1,0) (1,1) q (fun p => avoid _ (Or.inr (Or.inl
    (congrArg Subtype.val (side_one (1,0) (1,1) 1 rfl rfl p)))))
  have h₂ := edge_projection_zero H (0,0) (1,0) q (fun p => avoid _ (Or.inr (Or.inr (Or.inl
    (congrArg Subtype.val (side_two (0,0) (1,0) 0 rfl rfl p))))))
  have h₃ := edge_projection_zero H (0,1) (1,1) q (fun p => avoid _ (Or.inr (Or.inr (Or.inr
    (congrArg Subtype.val (side_two (0,1) (1,1) 1 rfl rfl p))))))
  have h₄ := edge_projection_zero H (0,0) (0,1) q (fun p => avoid _ (Or.inl
    (congrArg Subtype.val (side_one (0,0) (0,1) 0 rfl rfl p))))
  change (vertexStrip H 0 1 ≫ π.f 2) ≫ _ = 0
  rw [Category.assoc,π.comm 2 1,←Category.assoc]
  change (vertexStrip H 0 1 ≫ (chainComplexQ Y).d 2 1) ≫ π.f 1 = 0
  rw [ordered_boundary]
  change edge H (1,0) (1,1) ≫ π.f 1 = 0 at h₁
  change edge H (0,0) (1,0) ≫ π.f 1 = 0 at h₂
  change edge H (0,1) (1,1) ≫ π.f 1 = 0 at h₃
  change edge H (0,0) (0,1) ≫ π.f 1 = 0 at h₄
  simp only [Preadditive.sub_comp,Preadditive.add_comp,h₁,h₂,h₃,h₄,add_zero,sub_zero]

#print axioms outgoingRetainedPairMap
#print axioms outgoing_actual_BminusA_pointed_cycle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualRetainedOrderedLocalCycle
