import P029FiniteFiltration

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 2400000

namespace P029FiniteFiltration
universe u v
variable (X : ℕ → Type u) (Y : ℕ → Type v)
variable [∀q,AddCommGroup (X q)] [∀q,Module ℂ (X q)]
variable [∀q,AddCommGroup (Y q)] [∀q,Module ℂ (Y q)]
variable (dX : ∀q,X q →ₗ[ℂ] X (q+1)) (dY : ∀q,Y q →ₗ[ℂ] Y (q+1))
variable (f : ∀q,X q →+ Y q)

/-- Multiplication of both local differentials by the same original sign
preserves every representative and primitive comparison equation. -/
theorem comparison_sign (σ : ℂ) (hσ : σ*σ=1)
    (h : ComparisonWitness X Y (fun q => (dX q).toAddMonoidHom)
      (fun q => (dY q).toAddMonoidHom) f) :
    ComparisonWitness X Y (fun q => (σ • dX q).toAddMonoidHom)
      (fun q => (σ • dY q).toAddMonoidHom) f := by
  have twiceX (q : ℕ) (a : X q) : σ • (σ • a)=a := by rw [smul_smul,hσ,one_smul]
  have twiceY (q : ℕ) (a : Y q) : σ • (σ • a)=a := by rw [smul_smul,hσ,one_smul]
  have cancelX (q : ℕ) (a : X q) (ha : σ • a=0) : a=0 := by
    have hh := congrArg (fun z : X q => σ • z) ha
    rwa [twiceX,smul_zero] at hh
  have cancelY (q : ℕ) (a : Y q) (ha : σ • a=0) : a=0 := by
    have hh := congrArg (fun z : Y q => σ • z) ha
    rwa [twiceY,smul_zero] at hh
  constructor
  · intro b hb
    have hb' : dY 0 b=0 := cancelY 1 _ hb
    obtain ⟨a,ha,hf⟩ := h.lift_zero b hb'
    change dX 0 a=0 at ha
    refine ⟨a,?_,hf⟩
    change σ • dX 0 a=0
    rw [ha,smul_zero]
  · intro q b hb
    have hb' : dY (q+1) b=0 := cancelY (q+2) _ hb
    obtain ⟨a,c,ha,hc⟩ := h.lift_succ q b hb'
    change dX (q+1) a=0 at ha
    refine ⟨a,σ • c,?_,?_⟩
    · change σ • dX (q+1) a=0
      rw [ha,smul_zero]
    · change b-f (q+1) a=σ • dY q (σ • c)
      rw [map_smul,twiceY]
      exact hc
  · intro a ha hf
    exact h.kernel_zero a (cancelX 1 _ ha) hf
  · intro q a c ha hf
    have ha' : dX (q+1) a=0 := cancelX (q+2) _ ha
    have hf' : f (q+1) a=dY q (σ • c) := by
      rw [map_smul]
      exact hf
    obtain ⟨b,hb⟩ := h.kernel_succ q a (σ • c) ha' hf'
    refine ⟨σ • b,?_⟩
    change σ • dX q (σ • b)=a
    rw [map_smul,twiceX]
    exact hb

end P029FiniteFiltration
