import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC11BaseRestriction
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
open External.E01
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {k : ℕ}
abbrev BaseForm (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (k : ℕ) := ContinuousAlternatingMap ℝ X ℂ (Fin k)
def restrictL : FibreForm X k →L[ℝ] BaseForm X k := ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inl ℝ X ℝ)
def pullL : BaseForm X k →L[ℝ] FibreForm X k := ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.fst ℝ X ℝ)
def baseI (R : ℝ) (f : X × ℝ → FibreForm X (k+1)) (x : X) := restrictL (lowerI R f x)
def baseJ (g : X → BaseForm X k) := raiseJ (fun x => pullL (g x))
theorem baseJI_eq (R : ℝ) (f : X × ℝ → FibreForm X (k+1)) (hf : Continuous f) :
    baseJ (baseI R f) = raiseJ (lowerI R f) := by
  have hh (x : X) : pullL (restrictL (lowerI R f x)) = lowerI R f x := by
    let L := (pullL (X:=X) (k:=k)).comp restrictL
    let g := fun s : ℝ => insertT (f (x,s))
    have hc : Continuous g := (insertT (X:=X) (k:=k)).continuous.comp (hf.comp (continuous_const.prodMk continuous_id))
    have he : (fun s => L (g s)) = g := funext fun s => insertion_horizontal _
    exact (map_I L R g hc).symm.trans (congrArg (I R) he)
  exact congrArg raiseJ (funext hh)
theorem restrict_insert_raise (g : X → BaseForm X k) (x : X) (t : ℝ) :
    restrictL (insertT (baseJ g (x,t))) = kernel t • g x := by
  apply ContinuousAlternatingMap.ext; intro v
  change raiseJ (fun z : X => pullL (g z)) ((x,t) : X × ℝ) (Fin.cons ((0,1):X × ℝ) (fun j => (v j,0))) = kernel t • (g x v)
  rw [raiseJ_coefficient,Fin.sum_univ_succ]
  simp
  exact Or.inl rfl
theorem baseI_baseJ (R : ℝ) (hR : epsilon ≤ R) (g : X → BaseForm X k) (x : X) :
    baseI R (baseJ g) x = g x := by
  let f := fun t => insertT (baseJ g (x,t))
  let W := ContinuousAlternatingMap.alternatizeUncurryFin ((ContinuousLinearMap.snd ℝ X ℝ).smulRight (pullL (g x)))
  have hc0 : Continuous (fun t : ℝ => kernel t • W) := kernel_smooth.continuous.smul continuous_const
  have hc : Continuous f := (insertT (X:=X) (k:=k)).continuous.comp hc0
  have h := map_I (restrictL (X:=X) (k:=k)) R f hc
  have he : (fun t => restrictL (f t)) = J (g x) := funext (restrict_insert_raise g x)
  exact h.symm.trans ((congrArg (I R) he).trans (I_J R hR (g x)))
#print axioms baseJI_eq
#print axioms baseI_baseJ
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
