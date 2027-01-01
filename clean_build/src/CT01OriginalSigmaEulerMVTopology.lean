import CT01OriginalSigmaEulerCurrentCover
import CT01OriginalSigmaEulerRetained
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold CategoryTheory Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03.OriginalEulerCover
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261026 NativeActualSourceAnnulus
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualSeifertCap
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031055 GP031058
open CT01OriginalRetainedSignedSuppliers CT01OriginalIncomingExactSeamFill
open CT01OutgoingCutSignedClosure
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "Y" => OriginalSigma x d G
local notation "A" => ct01ActualRetained x d G
local notation "InC" => ct01ActualIncoming x d G
local notation "O" => ct01ActualOutgoing x d G
local notation "S" => (A ∪ InC)
local notation "T" => capAttachmentTimeOpen x d

def retainedSide : Set ↥S := Subtype.val ⁻¹' A
def incomingSide : Set ↥S := Subtype.val ⁻¹' InC

theorem firstCover :
    IsOpen (retainedSide x d G) ∧ IsOpen (incomingSide x d G) ∧
      retainedSide x d G ∪ incomingSide x d G = univ := by
  obtain ⟨ha,hi,_,_,_⟩ := ct01_actual_sigma_open_cover x d G
  exact ⟨ha.preimage continuous_subtype_val,hi.preimage continuous_subtype_val,
    eq_univ_of_forall fun p => p.property⟩

theorem finalCover : IsOpen S ∧ IsOpen O ∧ S ∪ O = univ := by
  obtain ⟨ha,hi,ho,_,e⟩ := ct01_actual_sigma_open_cover x d G
  exact ⟨ha.union hi,ho,(Set.union_assoc A InC O).trans e⟩

private def nestedSubtypeHomeo {X : Type} [TopologicalSpace X] {U V : Set X} (h : U ⊆ V) :
    ↥(Subtype.val ⁻¹' U : Set V) ≃ₜ U where
  toFun p := ⟨p.val.val,p.property⟩
  invFun p := ⟨⟨p.val,h p.property⟩,p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

def firstRetainedHomeo : retainedSide x d G ≃ₜ originalSurfacePortion x d G :=
  (nestedSubtypeHomeo subset_union_left).trans
    (retainedInDivisor_open x d G).isEmbedding.toHomeomorph.symm

def firstIncomingHomeo : incomingSide x d G ≃ₜ physicalIncomingDisk :=
  (nestedSubtypeHomeo subset_union_right).trans
    (incomingDiskInDivisor_isOpenEmbedding x d G).isEmbedding.toHomeomorph.symm

def firstOverlapHomeo : (Circle × T) ≃ₜ ↥(retainedSide x d G ∩ incomingSide x d G) :=
  (actual_CT01_incoming_sigma_intersection x d G).trans
    ((Homeomorph.setCongr (Set.inter_comm InC A)).trans
      (nestedSubtypeHomeo (U := A ∩ InC) (V := S) (fun _ h => Or.inl h.1) |>.symm))

def finalOverlapHomeo : (Circle × T) ≃ₜ ↥(S ∩ O) := by
  obtain ⟨_,_,_,sep,_⟩ := ct01_actual_sigma_open_cover x d G
  have e : O ∩ A = S ∩ O := by
    ext p
    constructor
    · exact fun hp => ⟨Or.inl hp.2,hp.1⟩
    · rintro ⟨hp|hp,hq⟩
      · exact ⟨hq,hp⟩
      · exact False.elim (Set.disjoint_left.mp sep hp hq)
  exact (actual_CT01_outgoing_sigma_intersection x d G).trans (Homeomorph.setCongr e)

def finalOutgoingTrimHomeo : O ≃ₜ outgoingParameterOpen x d :=
  (pushedOutgoingToFull_isOpenEmbedding x d G).isEmbedding.toHomeomorph.symm

def capTime : T :=
  ⟨capAttachmentWidth x d / 2,by linarith [capAttachmentWidth_pos x d],
    by linarith [capAttachmentWidth_pos x d]⟩

def angularHomotopyEquiv {X : Type} [TopologicalSpace X] {C0 : Set ℝ}
    (cv : Convex ℝ C0) (e : (Circle × C0) ≃ₜ X) (t : C0) : ContinuousMap.HomotopyEquiv Circle X := by
  let m : C(Circle,X) := ⟨fun z => e (z,t),e.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let p : C(X,Circle) := ⟨fun z => (e.symm z).1,continuous_fst.comp e.symm.continuous⟩
  have eq : p.comp m = ContinuousMap.id Circle := by
    apply ContinuousMap.ext
    intro z
    exact congrArg Prod.fst (e.symm_apply_apply (z,t))
  let J : unitInterval × X → ℝ :=
    fun q => (1-q.1.val)*((e.symm q.2).2:ℝ) + q.1.val*t.val
  have jmem (q : unitInterval × X) : J q ∈ C0 :=
    cv
      (e.symm q.2).2.property t.property (sub_nonneg.mpr q.1.property.2)
      q.1.property.1 (by ring)
  have cj : Continuous J := by
    unfold J
    fun_prop
  let h : C(unitInterval × X,X) :=
    ⟨fun q => e (p q.2,⟨J q,jmem q⟩),e.continuous.comp
        ((p.continuous.comp continuous_snd).prodMk (cj.subtype_mk _))⟩
  have H : ContinuousMap.Homotopy (ContinuousMap.id X) (m.comp p) := by
    refine ⟨h,?_,?_⟩
    · intro q
      change e (p q,⟨J (0,q),_⟩) = q
      rw [show (p q,⟨J (0,q),jmem (0,q)⟩) = e.symm q from
        Prod.ext rfl (Subtype.ext (by simp [J]))]
      exact e.apply_symm_apply q
    · intro q
      change e (p q,⟨J (1,q),_⟩) = e (p q,t)
      congr 1
      exact Prod.ext rfl (Subtype.ext (by simp [J]))
  exact {toFun := m, invFun := p, left_inv := by rw [eq], right_inv := ⟨H.symm⟩}

def firstRetainedCircleEquiv : ContinuousMap.HomotopyEquiv (retainedSide x d G) Circle :=
  (firstRetainedHomeo x d G).toHomotopyEquiv.trans
    ((actualRetainedCoreHomotopyEquiv x d G).trans
    (angularHomotopyEquiv (convex_Icc 0 1) (actualSourceAnnulusHomeomorph d.disk).symm
      closedAnnulusTimeZero).symm)

theorem first_retained_signed_clock_read (θ : Circle) :
    let t := capTime x d
    let p := (firstOverlapHomeo x d G) (θ,t)
    (firstRetainedHomeo x d G) ⟨p.val,p.property.1⟩ = exactCT08IncomingClock x d G t (1,θ) := by
  intro t p
  apply (retainedInDivisor_open x d G).injective
  have m := (retainedInDivisor_open x d G).isEmbedding.toHomeomorph.apply_symm_apply
    ((nestedSubtypeHomeo subset_union_left) (⟨p.val,p.property.1⟩ : retainedSide x d G))
  have lhs : retainedInDivisor x d G
      ((firstRetainedHomeo x d G) ⟨p.val,p.property.1⟩) = p.val.val := congrArg Subtype.val m
  rw [lhs]
  have r : p.val.val = incomingDiskInDivisor x d G (incomingDiskSeamPt x d (θ,t)) :=
    actual_CT01_incoming_sigma_intersection_read x d G (θ,t)
  rw [r]
  exact (exactCT08IncomingClock_top_posts x d G t θ).symm

theorem first_retained_angle_comp (θ : Circle) :
    let t := capTime x d
    let p := (firstOverlapHomeo x d G) (θ,t)
    (firstRetainedCircleEquiv x d G).toFun ⟨p.val,p.property.1⟩ = θ := by
  intro t p
  change actualSourceAngle x d
    (actual_CT08_retained_source_retraction x d G
      ((firstRetainedHomeo x d G) ⟨p.val,p.property.1⟩)) = θ
  rw [first_retained_signed_clock_read x d G θ]
  exact actualIncomingClock_retraction_angle x d G t θ

#print axioms firstCover
#print axioms finalCover
#print axioms firstOverlapHomeo
#print axioms finalOverlapHomeo
#print axioms angularHomotopyEquiv
#print axioms firstRetainedCircleEquiv
#print axioms first_retained_angle_comp
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03.OriginalEulerCover
