import P029GlobalMaps

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384
open Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Connecting
open SC01
universe u
variable (R A B : ℕ → Type u)
variable [∀q,AddCommGroup (R q)] [∀q,Module ℂ (R q)]
variable [∀q,AddCommGroup (A q)] [∀q,Module ℂ (A q)]
variable [∀q,AddCommGroup (B q)] [∀q,Module ℂ (B q)]

/-- Internal algebra of an actual degreewise split short exact cochain
sequence. The relative complex is retained through its proved kernel iso. -/
structure ExactData where
  dR : ∀q,R q →ₗ[ℂ] R (q+1)
  dA : ∀q,A q →ₗ[ℂ] A (q+1)
  dB : ∀q,B q →ₗ[ℂ] B (q+1)
  squareR : ∀q,(dR (q+1)).comp (dR q)=0
  squareA : ∀q,(dA (q+1)).comp (dA q)=0
  squareB : ∀q,(dB (q+1)).comp (dB q)=0
  projection : ∀q,A q →ₗ[ℂ] B q
  projection_chain : ∀q,(dB q).comp (projection q) = (projection (q+1)).comp (dA q)
  kernelIso : ∀q,R q ≃ₗ[ℂ] LinearMap.ker (projection q)
  kernel_chain : ∀q r,dA q (kernelIso q r).val = (kernelIso (q+1) (dR q r)).val
  sectionMap : ∀q,B q →ₗ[ℂ] A q
  section_right : ∀q,(projection q).comp (sectionMap q)=LinearMap.id

variable {R A B}
variable (S : ExactData R A B)

@[simp] theorem project_section (q : ℕ) (b : B q) :
    S.projection q (S.sectionMap q b)=b := LinearMap.congr_fun (S.section_right q) b

theorem projection_d (q : ℕ) (a : A q) :
    S.projection (q+1) (S.dA q a)=S.dB q (S.projection q a) :=
  (LinearMap.congr_fun (S.projection_chain q) a).symm

def derivativeLift (q : ℕ) : Cycles S.dB q →ₗ[ℂ] LinearMap.ker (S.projection (q+1)) :=
  ((S.dA q).comp ((S.sectionMap q).comp (Cycles S.dB q).subtype)).codRestrict _ (by
    intro b
    change S.projection (q+1) (S.dA q (S.sectionMap q b.val))=0
    rw [projection_d,project_section]
    exact b.property)

theorem derivativeLift_closed (q : ℕ) (b : Cycles S.dB q) :
    S.dR (q+1) ((S.kernelIso (q+1)).symm (derivativeLift S q b))=0 := by
  apply (S.kernelIso (q+2)).injective
  apply Subtype.ext
  rw [←S.kernel_chain,LinearEquiv.map_zero,Subtype.coe_mk]
  have h : (S.kernelIso (q+1)
      ((S.kernelIso (q+1)).symm (derivativeLift S q b))).val =
      S.dA q (S.sectionMap q b.val) :=
    congrArg Subtype.val ((S.kernelIso (q+1)).apply_symm_apply (derivativeLift S q b))
  rw [h]
  exact LinearMap.congr_fun (S.squareA q) (S.sectionMap q b.val)

def cycles (q : ℕ) : Cycles S.dB q →ₗ[ℂ] Cycles S.dR (q+1) :=
  ((S.kernelIso (q+1)).symm.toLinearMap.comp (derivativeLift S q)).codRestrict _
    (derivativeLift_closed S q)

theorem cycles_inclusion (q : ℕ) (b : Cycles S.dB q) :
    (S.kernelIso (q+1) (cycles S q b).val).val = S.dA q (S.sectionMap q b.val) :=
  congrArg Subtype.val ((S.kernelIso (q+1)).apply_symm_apply (derivativeLift S q b))

/-- Difference between a chosen cochain extension and any other extension. -/
def extensionDifference (q : ℕ) (b : B q) (a : A q) (ha : S.projection q a=b) : R q :=
  (S.kernelIso q).symm ⟨S.sectionMap q b-a,by
    change S.projection q (S.sectionMap q b-a)=0
    rw [map_sub,project_section,ha,sub_self]⟩

theorem extensionDifference_inclusion (q : ℕ) (b : B q) (a : A q) (ha : S.projection q a=b) :
    (S.kernelIso q (extensionDifference S q b a ha)).val=S.sectionMap q b-a :=
  congrArg Subtype.val ((S.kernelIso q).apply_symm_apply _)

theorem difference_primitive (q : ℕ) (b : Cycles S.dB q) (a : A q)
    (ha : S.projection q a=b.val) (r : R (q+1))
    (hr : (S.kernelIso (q+1) r).val=S.dA q a) :
    S.dR q (extensionDifference S q b.val a ha)=(cycles S q b).val-r := by
  apply (S.kernelIso (q+1)).injective
  apply Subtype.ext
  rw [←S.kernel_chain,extensionDifference_inclusion,map_sub,map_sub]
  change S.dA q (S.sectionMap q b.val)-S.dA q a =
    (S.kernelIso (q+1) (cycles S q b).val).val-(S.kernelIso (q+1) r).val
  rw [cycles_inclusion,hr]

theorem cycles_boundaries (q : ℕ) :
    Boundaries S.dB S.squareB q ≤ (Boundaries S.dR S.squareR (q+1)).comap (cycles S q) := by
  cases q with
  | zero => exact bot_le
  | succ q =>
    intro b hb
    change ∃ v,dToCycles S.dB S.squareB q v=b at hb
    rcases hb with ⟨v,rfl⟩
    let a := S.dA q (S.sectionMap q v)
    have ha : S.projection (q+1) a=(dToCycles S.dB S.squareB q v).val := by
      change S.projection (q+1) (S.dA q (S.sectionMap q v))=S.dB q v
      rw [projection_d,project_section]
    have hd : S.dA (q+1) a=0 := LinearMap.congr_fun (S.squareA q) (S.sectionMap q v)
    change ∃r,dToCycles S.dR S.squareR (q+1) r=cycles S (q+1) (dToCycles S.dB S.squareB q v)
    refine ⟨extensionDifference S (q+1) (dToCycles S.dB S.squareB q v).val a ha,?_⟩
    apply Subtype.ext
    have he := difference_primitive S (q+1) (dToCycles S.dB S.squareB q v) a ha 0 (by
      rw [LinearEquiv.map_zero]
      exact hd.symm)
    change S.dR (q+1) _ = _
    simpa only [sub_zero] using he

/-- Connecting homomorphism on the unchanged SC01 kernel/range quotients. -/
def cohomology (q : ℕ) : Cohomology S.dB S.squareB q →ₗ[ℂ]
    Cohomology S.dR S.squareR (q+1) :=
  Submodule.mapQ _ _ (cycles S q) (cycles_boundaries S q)

/-- Every actual extension gives the same connecting class. The displayed
primitive is the difference of that extension and the chosen linear section. -/
theorem cohomology_mk_of_lift (q : ℕ) (b : Cycles S.dB q) (a : A q)
    (ha : S.projection q a=b.val) (r : Cycles S.dR (q+1))
    (hr : (S.kernelIso (q+1) r.val).val=S.dA q a) :
    cohomology S q ((Boundaries S.dB S.squareB q).mkQ b)=
      (Boundaries S.dR S.squareR (q+1)).mkQ r := by
  apply sub_eq_zero.mp
  change (Boundaries S.dR S.squareR (q+1)).mkQ (cycles S q b)-
    (Boundaries S.dR S.squareR (q+1)).mkQ r=0
  rw [←map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change ∃ u,dToCycles S.dR S.squareR q u=cycles S q b-r
  exact ⟨extensionDifference S q b.val a ha,
    Subtype.ext (difference_primitive S q b a ha r.val hr)⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Connecting
