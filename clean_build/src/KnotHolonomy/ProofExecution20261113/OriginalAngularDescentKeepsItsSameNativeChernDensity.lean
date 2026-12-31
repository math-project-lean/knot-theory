import KnotHolonomy.ProofExecution20261113.OriginalCyclicSphereQuotientKeepsItsSameAngularConnection
import KnotHolonomy.ProofExecution20261113.OriginalRemovedSphereChartsBuildTheirSameNativeSU2Connection
import KnotHolonomy.ProofExecution20261113.OriginalNativeKillingReadbackGivesTheCoverChargeIntegral
import KnotHolonomy.ProofExecution20261113.OriginalLocalKillingCurvatureDataGiveTheActualCoverIntegral

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
open Set Filter MeasureTheory Matrix Bundle Manifold Function KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise Bundle

namespace KnotHolonomy.ProofExecution20261113.OriginalAngularDescentKeepsItsSameNativeChernDensity

def ExpectedActualType0 : Prop := (
  let S := S4StereographicMetric.S4
  let X := S4StereographicMetric.E4
  let _E5 := S4StereographicMetric.E5
  let I := 𝓡 4
  let _M := Matrix (Fin 2) (Fin 2) ℂ
  let _V := fun p : S => TangentSpace I p
  let normal := fun p : S => Complex.mk (p.1 3) (p.1 4)
  let O : Set S := {p | normal p ≠ 0}
  let σ := S4StereographicMetric.sphereMap
  let density4 := S4StereographicMetric.conformalDensity
  let _b := S4StereographicMetric.basis
  ∀ ν : ℕ, 0 < ν →
  let h := fun z : ℂ => (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ ν
  let h0 := fun z : ℂ => if z = 0 then 0 else z ^ ν / ((‖z‖ ^ (ν - 1) : ℝ) : ℂ)
  let z := fun x : X => Complex.mk (x 2) (x 3)
  let Q := fun x : X => (!₂[x 0,x 1,(h (z x)).re,(h (z x)).im] : X)
  let _O₄ : Set X := {x | z x ≠ 0}
  ∀ qSphere : S → S,
  (∀ p (j : Fin 3), (qSphere p).1 (Fin.castLE (by decide : 3 ≤ 5) j) =
    p.1 (Fin.castLE (by decide : 3 ≤ 5) j)) →
  (∀ p, normal (qSphere p) = h0 (normal p)) →
  
  (∀ z : ℂ, h0 z = h z) ∧
    (∀ c x, qSphere (σ c x) = σ c (Q x)) ∧
    (∀ x, ‖Q x‖ = ‖x‖ ∧ density4 (Q x) = density4 x) ∧
    (∀ p, p ∈ O ↔ qSphere p ∈ O)
)

def ExpectedActualType1 : Prop := (
  let S := S4StereographicMetric.S4
  let X := S4StereographicMetric.E4
  let _E5 := S4StereographicMetric.E5
  let I := 𝓡 4
  let _M := Matrix (Fin 2) (Fin 2) ℂ
  let _V := fun p : S => TangentSpace I p
  let normal := fun p : S => Complex.mk (p.1 3) (p.1 4)
  let _O : Set S := {p | normal p ≠ 0}
  let _σ := S4StereographicMetric.sphereMap
  let density4 := S4StereographicMetric.conformalDensity
  let _b := S4StereographicMetric.basis
  ∀ ν : ℕ, 0 < ν →
  let h := fun z : ℂ => (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ ν
  let _h0 := fun z : ℂ => if z = 0 then 0 else z ^ ν / ((‖z‖ ^ (ν - 1) : ℝ) : ℂ)
  let z := fun x : X => Complex.mk (x 2) (x 3)
  let Q := fun x : X => (!₂[x 0,x 1,(h (z x)).re,(h (z x)).im] : X)
  let O₄ : Set X := {x | z x ≠ 0}
  
  ContDiffOn ℝ ∞ Q O₄ ∧
    (∀ x ∈ O₄, LinearMap.det (fderiv ℝ Q x).toLinearMap = (ν : ℝ)) ∧
    ∀ x ∈ O₄, density4 (Q x) * |LinearMap.det (fderiv ℝ Q x).toLinearMap| = (ν : ℝ) * density4 x
)

def ExpectedActualType2 : Prop := (
  let S := S4StereographicMetric.S4
  let _X := S4StereographicMetric.E4
  let _E5 := S4StereographicMetric.E5
  let I := 𝓡 4
  let M := Matrix (Fin 2) (Fin 2) ℂ
  let V := fun p : S => TangentSpace I p
  let normal := fun p : S => Complex.mk (p.1 3) (p.1 4)
  let _O : Set S := {p | normal p ≠ 0}
  let _σ := S4StereographicMetric.sphereMap
  let _density4 := S4StereographicMetric.conformalDensity
  let _b := S4StereographicMetric.basis
  let Cov := (p : S) → V p →L[ℝ] M
  let Grid := Fin 2 → Fin 2 → (p : S) → V p →L[ℝ] ℂ
  let gridRead := fun (A : Grid) (p : S) (v : V p) => Matrix.of (fun i j => A i j p v)
  let TP := TangentBundle I S
  let _tπ := fun v : TP => v.proj
  
  ∀ (W : Set S) (D : Grid), ∃ B : Cov,
    (∀ p v, B p v = gridRead D p v) ∧
    ∀ B' : Cov, (∀ p ∈ W, ∀ v, B' p v = gridRead D p v) →
      ∀ p ∈ W, B' p = B p
)

def ExpectedActualType3 : Prop := (
  let S := S4StereographicMetric.S4
  let _X := S4StereographicMetric.E4
  let _E5 := S4StereographicMetric.E5
  let I := 𝓡 4
  let M := Matrix (Fin 2) (Fin 2) ℂ
  let V := fun p : S => TangentSpace I p
  let normal := fun p : S => Complex.mk (p.1 3) (p.1 4)
  let _O : Set S := {p | normal p ≠ 0}
  let _σ := S4StereographicMetric.sphereMap
  let _density4 := S4StereographicMetric.conformalDensity
  let _b := S4StereographicMetric.basis
  let Cov := (p : S) → V p →L[ℝ] M
  let Grid := Fin 2 → Fin 2 → (p : S) → V p →L[ℝ] ℂ
  let gridRead := fun (A : Grid) (p : S) (v : V p) => Matrix.of (fun i j => A i j p v)
  let TP := TangentBundle I S
  let tπ := fun v : TP => v.proj
  
  ∀ (W : Set S) (D : Grid) (B : Cov), IsOpen W →
    (∀ i j : Fin 2, ContMDiffOn I.tangent 𝓘(ℝ,ℂ) ∞
      (fun v : TP => D i j v.proj v.snd) (tπ ⁻¹' W)) →
    (∀ p ∈ W, ∀ v, B p v = gridRead D p v) →
    ∀ i j : Fin 2, ContMDiffOn I.tangent 𝓘(ℝ,ℂ) ∞
      (fun v : TP => B v.proj v.snd i j) (tπ ⁻¹' W)
)

def ExpectedActualType4 : Prop := (
  let S := S4StereographicMetric.S4
  let X := S4StereographicMetric.E4
  let _E5 := S4StereographicMetric.E5
  let I := 𝓡 4
  let M := Matrix (Fin 2) (Fin 2) ℂ
  let V := fun p : S => TangentSpace I p
  let normal := fun p : S => Complex.mk (p.1 3) (p.1 4)
  let O : Set S := {p | normal p ≠ 0}
  let _σ := S4StereographicMetric.sphereMap
  let _density4 := S4StereographicMetric.conformalDensity
  let _b := S4StereographicMetric.basis
  ∀ ν : ℕ, 0 < ν →
  let h := fun z : ℂ => (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ ν
  let h0 := fun z : ℂ => if z = 0 then 0 else z ^ ν / ((‖z‖ ^ (ν - 1) : ℝ) : ℂ)
  let z := fun x : X => Complex.mk (x 2) (x 3)
  let _Q := fun x : X => (!₂[x 0,x 1,(h (z x)).re,(h (z x)).im] : X)
  let _O₄ : Set X := {x | z x ≠ 0}
  ∀ qSphere : S → S,
  (∀ p (j : Fin 3), (qSphere p).1 (Fin.castLE (by decide : 3 ≤ 5) j) =
    p.1 (Fin.castLE (by decide : 3 ≤ 5) j)) →
  (∀ p, normal (qSphere p) = h0 (normal p)) →
  let Cov := (p : S) → V p →L[ℝ] M
  let Grid := Fin 2 → Fin 2 → (p : S) → V p →L[ℝ] ℂ
  let _gridRead := fun (A : Grid) (p : S) (v : V p) => Matrix.of (fun i j => A i j p v)
  let TP := TangentBundle I S
  let _tπ := fun v : TP => v.proj
  
  ∀ ell : ℕ,
    let H := KnotHolonomy.Analysis.SU2AngularConnection.H
    let K := fun w : ℂ => Matrix.diagonal ![w ^ (-(ell : ℤ)), w ^ (ell : ℤ)]
    let k := fun p : S => K (normal p / (‖normal p‖ : ℂ))
    let dk := fun (p : S) (v : V p) => Matrix.of (fun i j : Fin 2 =>
      mvfderiv I (fun y : S => k y i j) p v)
    let dAngle := fun (p : S) (v : V p) => (mvfderiv I normal p v / normal p).im
    ∀ (W : Set S) (A B : Cov), W ⊆ O →
      (∀ p ∈ W, ∀ v, B (qSphere p) (mfderiv I I qSphere p v) =
        (k p).conjTranspose * A p v * k p -
          (((ell : ℝ) / ν) * dAngle (qSphere p) (mfderiv I I qSphere p v)) • H) →
      ∀ p ∈ W, ∀ v, A p v =
        k p * B (qSphere p) (mfderiv I I qSphere p v) * (k p).conjTranspose -
          dk p v * (k p).conjTranspose
)

def ExpectedActualType5 : Prop := (
  let S := S4StereographicMetric.S4
  let X := S4StereographicMetric.E4
  let _E5 := S4StereographicMetric.E5
  let I := 𝓡 4
  let M := Matrix (Fin 2) (Fin 2) ℂ
  let V := fun p : S => TangentSpace I p
  let normal := fun p : S => Complex.mk (p.1 3) (p.1 4)
  let _O : Set S := {p | normal p ≠ 0}
  let σ := S4StereographicMetric.sphereMap
  let _density4 := S4StereographicMetric.conformalDensity
  let b := S4StereographicMetric.basis
  let Cov := (p : S) → V p →L[ℝ] M
  let Grid := Fin 2 → Fin 2 → (p : S) → V p →L[ℝ] ℂ
  let _gridRead := fun (A : Grid) (p : S) (v : V p) => Matrix.of (fun i j => A i j p v)
  let TP := TangentBundle I S
  let tπ := fun v : TP => v.proj
  
  ∀ (W : Set S) (B : Cov), IsOpen W →
    (∀ i j : Fin 2, ContMDiffOn I.tangent 𝓘(ℝ,ℂ) ∞
      (fun v : TP => B v.proj v.snd i j) (tπ ⁻¹' W)) →
    ∀ (c : Bool) (k : Fin 4), ContDiffOn ℝ ∞
      (fun x : X => B (σ c x) (S4StereographicMetric.nativeTangent c x (b k))) (σ c ⁻¹' W)
)

def ExpectedActualType6 : Prop := (
  let X := S4StereographicMetric.E4
  let M := Matrix (Fin 2) (Fin 2) ℂ
  let b := S4StereographicMetric.basis
  let Curv := fun (A : Fin 4 → X → M) (i j : Fin 4) (x : X) =>
    fderiv ℝ (A j) x (b i) - fderiv ℝ (A i) x (b j) + A i x * A j x - A j x * A i x
  let Wedge := fun (F : Fin 4 → Fin 4 → M) =>
    (2 : ℂ) * Matrix.trace (F 0 1 * F 2 3 - F 0 2 * F 1 3 + F 0 3 * F 1 2)
  let _coeff := fun (A : Fin 4 → X → M) (x : X) => Wedge (fun i j => Curv A i j x)
  
  ∀ (W : Set X) (A B : Fin 4 → X → M)
    (g : X → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2), IsOpen W →
    (∀ i, ContDiffOn ℝ ∞ (A i) W) → (∀ i, ContDiffOn ℝ ∞ (B i) W) →
    ContDiffOn ℝ ∞ (fun x => (g x : M)) W →
    (∀ i x, x ∈ W → A i x = (g x : M) * B i x * (((g x)⁻¹ : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) : M) -
      fderiv ℝ (fun y => (g y : M)) x (b i) * (((g x)⁻¹ : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) : M)) →
    ∀ i j x, x ∈ W → Curv A i j x = (g x : M) * Curv B i j x * (((g x)⁻¹ : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) : M)
)

def ExpectedActualType7 : Prop := (
  let X := S4StereographicMetric.E4
  let M := Matrix (Fin 2) (Fin 2) ℂ
  let b := S4StereographicMetric.basis
  let Curv := fun (A : Fin 4 → X → M) (i j : Fin 4) (x : X) =>
    fderiv ℝ (A j) x (b i) - fderiv ℝ (A i) x (b j) + A i x * A j x - A j x * A i x
  let Wedge := fun (F : Fin 4 → Fin 4 → M) =>
    (2 : ℂ) * Matrix.trace (F 0 1 * F 2 3 - F 0 2 * F 1 3 + F 0 3 * F 1 2)
  let _coeff := fun (A : Fin 4 → X → M) (x : X) => Wedge (fun i j => Curv A i j x)
  
  ∀ (F : Fin 4 → Fin 4 → M) (g : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2),
    Wedge (fun i j => (g : M) * F i j * ((g⁻¹ : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) : M)) = Wedge F
)

def ExpectedActualType8 : Prop := (
  let S := S4StereographicMetric.S4
  let X := S4StereographicMetric.E4
  let _E5 := S4StereographicMetric.E5
  let I := 𝓡 4
  let M := Matrix (Fin 2) (Fin 2) ℂ
  let _V := fun p : S => TangentSpace I p
  let normal := fun p : S => Complex.mk (p.1 3) (p.1 4)
  let _O : Set S := {p | normal p ≠ 0}
  let _σ := S4StereographicMetric.sphereMap
  let _density4 := S4StereographicMetric.conformalDensity
  let b := S4StereographicMetric.basis
  ∀ ν : ℕ, 0 < ν →
  let h := fun z : ℂ => (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ ν
  let _h0 := fun z : ℂ => if z = 0 then 0 else z ^ ν / ((‖z‖ ^ (ν - 1) : ℝ) : ℂ)
  let z := fun x : X => Complex.mk (x 2) (x 3)
  let Q := fun x : X => (!₂[x 0,x 1,(h (z x)).re,(h (z x)).im] : X)
  let O₄ : Set X := {x | z x ≠ 0}
  let Curv := fun (A : Fin 4 → X → M) (i j : Fin 4) (x : X) =>
    fderiv ℝ (A j) x (b i) - fderiv ℝ (A i) x (b j) + A i x * A j x - A j x * A i x
  let Wedge := fun (F : Fin 4 → Fin 4 → M) =>
    (2 : ℂ) * Matrix.trace (F 0 1 * F 2 3 - F 0 2 * F 1 3 + F 0 3 * F 1 2)
  let coeff := fun (A : Fin 4 → X → M) (x : X) => Wedge (fun i j => Curv A i j x)
  
  ∀ (W : Set X) (A B : Fin 4 → X → M)
    (g : X → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2), IsOpen W → W ⊆ O₄ →
    (∀ i, ContDiffOn ℝ ∞ (A i) W) → (∀ i, ContDiffOn ℝ ∞ (B i) (Q '' W)) →
    ContDiffOn ℝ ∞ (fun x => (g x : M)) W →
    (∀ i x, x ∈ W →
      let C := ∑ j : Fin 4, ((fderiv ℝ Q x (b i)) j) • B j (Q x)
      A i x = (g x : M) * C * (((g x)⁻¹ : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) : M) -
        fderiv ℝ (fun y => (g y : M)) x (b i) * (((g x)⁻¹ : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) : M)) →
    ∀ x ∈ W, coeff A x = (ν : ℂ) * coeff B (Q x)
)

def ExpectedActualType9 : Prop := (
  let S := S4StereographicMetric.S4
  let X := S4StereographicMetric.E4
  let _E5 := S4StereographicMetric.E5
  let I := 𝓡 4
  let _M := Matrix (Fin 2) (Fin 2) ℂ
  let _V := fun p : S => TangentSpace I p
  let normal := fun p : S => Complex.mk (p.1 3) (p.1 4)
  let O : Set S := {p | normal p ≠ 0}
  let _σ := S4StereographicMetric.sphereMap
  let _density4 := S4StereographicMetric.conformalDensity
  let _b := S4StereographicMetric.basis
  ∀ ν : ℕ, 0 < ν →
  let h := fun z : ℂ => (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ ν
  let h0 := fun z : ℂ => if z = 0 then 0 else z ^ ν / ((‖z‖ ^ (ν - 1) : ℝ) : ℂ)
  let z := fun x : X => Complex.mk (x 2) (x 3)
  let _Q := fun x : X => (!₂[x 0,x 1,(h (z x)).re,(h (z x)).im] : X)
  let _O₄ : Set X := {x | z x ≠ 0}
  ∀ qSphere : S → S,
  (∀ p (j : Fin 3), (qSphere p).1 (Fin.castLE (by decide : 3 ≤ 5) j) =
    p.1 (Fin.castLE (by decide : 3 ≤ 5) j)) →
  (∀ p, normal (qSphere p) = h0 (normal p)) →
  
  ∀ (up : S → ℂ), ContMDiffOn I 𝓘(ℝ,ℂ) ∞ up O →
    (∀ p ∈ O, ∀ p' ∈ O, qSphere p = qSphere p' → up p = up p') →
    ∃ down : S → ℂ,
      ContMDiffOn I 𝓘(ℝ,ℂ) ∞ down O ∧
      (∀ p ∉ O, down p = 0) ∧
      (∀ p ∈ O, up p = (ν : ℂ) * down (qSphere p)) ∧
      ∀ other : S → ℂ, (∀ p ∉ O, other p = 0) →
        (∀ p ∈ O, up p = (ν : ℂ) * other (qSphere p)) → other = down
)

def ExpectedActualType10 : Prop := (
  let S := S4StereographicMetric.S4
  let X := S4StereographicMetric.E4
  let _E5 := S4StereographicMetric.E5
  let I := 𝓡 4
  let M := Matrix (Fin 2) (Fin 2) ℂ
  let V := fun p : S => TangentSpace I p
  let normal := fun p : S => Complex.mk (p.1 3) (p.1 4)
  let O : Set S := {p | normal p ≠ 0}
  let σ := S4StereographicMetric.sphereMap
  let density4 := S4StereographicMetric.conformalDensity
  let b := S4StereographicMetric.basis
  ∀ ν : ℕ, 0 < ν →
  let h := fun z : ℂ => (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ ν
  let h0 := fun z : ℂ => if z = 0 then 0 else z ^ ν / ((‖z‖ ^ (ν - 1) : ℝ) : ℂ)
  let z := fun x : X => Complex.mk (x 2) (x 3)
  let Q := fun x : X => (!₂[x 0,x 1,(h (z x)).re,(h (z x)).im] : X)
  let O₄ : Set X := {x | z x ≠ 0}
  ∀ qSphere : S → S,
  (∀ p (j : Fin 3), (qSphere p).1 (Fin.castLE (by decide : 3 ≤ 5) j) =
    p.1 (Fin.castLE (by decide : 3 ≤ 5) j)) →
  (∀ p, normal (qSphere p) = h0 (normal p)) →
  let Cov := (p : S) → V p →L[ℝ] M
  let Grid := Fin 2 → Fin 2 → (p : S) → V p →L[ℝ] ℂ
  let _gridRead := fun (A : Grid) (p : S) (v : V p) => Matrix.of (fun i j => A i j p v)
  let TP := TangentBundle I S
  let _tπ := fun v : TP => v.proj
  let Curv := fun (A : Fin 4 → X → M) (i j : Fin 4) (x : X) =>
    fderiv ℝ (A j) x (b i) - fderiv ℝ (A i) x (b j) + A i x * A j x - A j x * A i x
  let Wedge := fun (F : Fin 4 → Fin 4 → M) =>
    (2 : ℂ) * Matrix.trace (F 0 1 * F 2 3 - F 0 2 * F 1 3 + F 0 3 * F 1 2)
  let coeff := fun (A : Fin 4 → X → M) (x : X) => Wedge (fun i j => Curv A i j x)
  
  let coord := fun (B : Cov) (c : Bool) (i : Fin 4) (x : X) =>
    B (σ c x) (S4StereographicMetric.nativeTangent c x (b i))
  ∀ (U : S → Set S) (B : S → Cov) (up down : S → ℂ),
    (∀ p ∈ O, up p = (ν : ℂ) * down (qSphere p)) →
    (∀ (c : Bool) (j : S) (x : X), x ∈ O₄ → σ c x ∈ U j →
      (ν : ℂ) * coeff (coord (B j) c) (Q x) = (density4 x : ℂ) * up (σ c x)) →
    ∀ (c : Bool) (j : S) (y : X), y ∈ O₄ → σ c y ∈ qSphere '' U j →
      coeff (coord (B j) c) y = (density4 y : ℂ) * down (σ c y)
)

def ExpectedActualType11 : Prop := (
  let S := S4StereographicMetric.S4
  let X := S4StereographicMetric.E4
  let _E5 := S4StereographicMetric.E5
  let I := 𝓡 4
  let M := Matrix (Fin 2) (Fin 2) ℂ
  let V := fun p : S => TangentSpace I p
  let normal := fun p : S => Complex.mk (p.1 3) (p.1 4)
  let O : Set S := {p | normal p ≠ 0}
  let σ := S4StereographicMetric.sphereMap
  let density4 := S4StereographicMetric.conformalDensity
  let b := S4StereographicMetric.basis
  ∀ ν : ℕ, 0 < ν →
  let h := fun z : ℂ => (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ ν
  let h0 := fun z : ℂ => if z = 0 then 0 else z ^ ν / ((‖z‖ ^ (ν - 1) : ℝ) : ℂ)
  let z := fun x : X => Complex.mk (x 2) (x 3)
  let Q := fun x : X => (!₂[x 0,x 1,(h (z x)).re,(h (z x)).im] : X)
  let O₄ : Set X := {x | z x ≠ 0}
  ∀ qSphere : S → S,
  (∀ p (j : Fin 3), (qSphere p).1 (Fin.castLE (by decide : 3 ≤ 5) j) =
    p.1 (Fin.castLE (by decide : 3 ≤ 5) j)) →
  (∀ p, normal (qSphere p) = h0 (normal p)) →
  let Cov := (p : S) → V p →L[ℝ] M
  let Grid := Fin 2 → Fin 2 → (p : S) → V p →L[ℝ] ℂ
  let _gridRead := fun (A : Grid) (p : S) (v : V p) => Matrix.of (fun i j => A i j p v)
  let TP := TangentBundle I S
  let _tπ := fun v : TP => v.proj
  let Curv := fun (A : Fin 4 → X → M) (i j : Fin 4) (x : X) =>
    fderiv ℝ (A j) x (b i) - fderiv ℝ (A i) x (b j) + A i x * A j x - A j x * A i x
  let Wedge := fun (F : Fin 4 → Fin 4 → M) =>
    (2 : ℂ) * Matrix.trace (F 0 1 * F 2 3 - F 0 2 * F 1 3 + F 0 3 * F 1 2)
  let coeff := fun (A : Fin 4 → X → M) (x : X) => Wedge (fun i j => Curv A i j x)
  
  letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace
  letI : BorelSpace S := S4RoundVolume.borelSpace
  let coord := fun (B : Cov) (c : Bool) (i : Fin 4) (x : X) =>
    B (σ c x) (S4StereographicMetric.nativeTangent c x (b i))
  ∀ (U : S → Set S) (B : S → Cov) (up : S → ℂ), ContMDiffOn I 𝓘(ℝ,ℂ) ∞ up O →
    (∀ p ∈ O, ∀ p' ∈ O, qSphere p = qSphere p' → up p = up p') →
    (∀ (c : Bool) (j : S) (x : X), x ∈ O₄ → σ c x ∈ U j →
      (ν : ℂ) * coeff (coord (B j) c) (Q x) = (density4 x : ℂ) * up (σ c x)) →
    ∃ down : S → ℂ, ContMDiffOn I 𝓘(ℝ,ℂ) ∞ down O ∧ Measurable down ∧
      (∀ p ∉ O, down p = 0) ∧
      (∀ p ∈ O, up p = (ν : ℂ) * down (qSphere p)) ∧
      (∀ (c : Bool) (j : S) (y : X), y ∈ O₄ → σ c y ∈ qSphere '' U j →
        coeff (coord (B j) c) y = (density4 y : ℂ) * down (σ c y))
)

private abbrev a183Sphere := S4StereographicMetric.S4
private abbrev a183X := S4StereographicMetric.E4
private abbrev a183I := 𝓡 4
private abbrev a183Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev a183SU2 := KnotHolonomy.Analysis.SU2BoundaryPlane.SU2
private abbrev a183Cov := (p : a183Sphere) → TangentSpace a183I p →L[ℝ] a183Mat
private abbrev a183Grid := Fin 2 → Fin 2 → (p : a183Sphere) → TangentSpace a183I p →L[ℝ] ℂ
private abbrev a183TP := TangentBundle a183I a183Sphere

theorem the_actual_descended_entry_grid_gives_its_unique_matrix_covector : ExpectedActualType2 := by
  dsimp only [ExpectedActualType2]
  intro W D
  let B : a183Cov := fun p => ContinuousLinearMap.pi (fun i : Fin 2 =>
    ContinuousLinearMap.pi (fun j : Fin 2 => D i j p))
  refine ⟨B, ?_, ?_⟩
  · intro p v
    rfl
  · intro B' hB p hp
    apply ContinuousLinearMap.ext
    intro v
    exact hB p hp v

theorem the_actual_descended_matrix_covector_keeps_every_smooth_tangent_entry :
    ExpectedActualType3 := by
  dsimp only [ExpectedActualType3]
  intro W D B _hW hD hB i j
  apply (hD i j).congr
  intro v hv
  have h := hB v.proj hv v.snd
  exact congrArg (fun A : a183Mat => A i j) h

private theorem a183_su_inv_left (g : a183SU2) :
    ((g⁻¹ : a183SU2) : a183Mat) * (g : a183Mat) = 1 := by
  change ((g⁻¹ * g : a183SU2) : a183Mat) = 1
  simp

private theorem a183_su_inv_right (g : a183SU2) :
    (g : a183Mat) * ((g⁻¹ : a183SU2) : a183Mat) = 1 := by
  change ((g * g⁻¹ : a183SU2) : a183Mat) = 1
  simp

theorem the_same_ordered_curvature_wedge_keeps_matrix_trace_under_conjugation :
    ExpectedActualType7 := by
  dsimp only [ExpectedActualType7]
  intro F g
  let G : a183Mat := g
  let H : a183Mat := (g⁻¹ : a183SU2)
  have hHG : H * G = 1 := a183_su_inv_left g
  have hCollapse (X Y : a183Mat) :
      (G * X * H) * (G * Y * H) = G * (X * Y) * H := by
    calc
      _ = G * X * (H * G) * Y * H := by simp only [mul_assoc]
      _ = _ := by simp only [hHG, mul_one, mul_assoc]
  have traceEq (X : a183Mat) : Matrix.trace (G * X * H) = Matrix.trace X := by
    rw [Matrix.trace_mul_comm (G * X) H]
    rw [← mul_assoc, hHG, one_mul]
  change (2 : ℂ) * Matrix.trace
      ((G * F 0 1 * H) * (G * F 2 3 * H) - (G * F 0 2 * H) * (G * F 1 3 * H) +
        (G * F 0 3 * H) * (G * F 1 2 * H)) = _
  rw [hCollapse, hCollapse, hCollapse]
  have comb (X Y Z : a183Mat) :
      G * X * H - G * Y * H + G * Z * H = G * (X - Y + Z) * H := by
    simp only [mul_sub, mul_add, sub_mul, add_mul]
  rw [comb, traceEq]

private abbrev a183TE := TangentBundle 𝓘(ℝ,a183X) a183X

private def a183MatrixAssembly : (Fin 2 → Fin 2 → ℂ) →L[ℝ] a183Mat :=
  (show (Fin 2 → Fin 2 → ℂ) →ₗ[ℝ] a183Mat from
    { toFun := Matrix.of
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearMap

private theorem a183SmoothMatrix {D : Set a183X} {M : a183X → a183Mat}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => M x i j) D) : ContDiffOn ℝ ∞ M D := by
  have hEntries : ContDiffOn ℝ ∞ (fun x (i j : Fin 2) => M x i j) D :=
    contDiffOn_pi.mpr (fun i => contDiffOn_pi.mpr (fun j => h i j))
  exact a183MatrixAssembly.contDiff.comp_contDiffOn hEntries

private theorem a183SmoothTangentRead {D : Set a183X} (hD : IsOpen D)
    (N : a183X → a183Sphere) (hN : ContMDiffOn 𝓘(ℝ,a183X) a183I ∞ N D) (w : a183X) :
    ContMDiffOn 𝓘(ℝ,a183X) a183I.tangent ∞
      (fun x => (⟨N x,mfderiv 𝓘(ℝ,a183X) a183I N x w⟩ : a183TP)) D := by
  let seed : a183X → a183TE := fun x => ⟨x,w⟩
  have hSeed : ContMDiff 𝓘(ℝ,a183X) 𝓘(ℝ,a183X).tangent ∞ seed := by
    intro x
    change ContMDiffAt 𝓘(ℝ,a183X) (𝓘(ℝ,a183X).prod 𝓘(ℝ,a183X)) ∞
      (fun y => (⟨y,w⟩ : a183TE)) x
    refine (Bundle.contMDiffAt_section (IB := 𝓘(ℝ,a183X))
      (E := TangentSpace (𝓘(ℝ,a183X))) (s := fun _ : a183X => w) x).mpr ?_
    simpa only [trivializationAt_model_space_apply] using
      (contMDiffAt_const (I := 𝓘(ℝ,a183X)) (x := x) (c := w))
  have ht := hN.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hD.uniqueMDiffOn
  have hc := ht.comp hSeed.contMDiffOn (fun x hx => hx)
  refine hc.congr (fun x hx => ?_)
  change (⟨N x,mfderiv 𝓘(ℝ,a183X) a183I N x w⟩ : a183TP) =
    ⟨N x,mfderivWithin 𝓘(ℝ,a183X) a183I N D x w⟩
  rw [mfderivWithin_of_mem_nhds (hD.mem_nhds hx)]

theorem the_same_regular_chart_covector_has_smooth_stereographic_coefficients :
    ExpectedActualType5 := by
  dsimp only [ExpectedActualType5]
  intro W B hW hB c k
  let N : a183X → a183Sphere := S4StereographicMetric.sphereMap c
  let D : Set a183X := N ⁻¹' W
  have hN : ContMDiff 𝓘(ℝ,a183X) a183I ∞ N :=
    S4StereographicMetric.sphereMap_smooth c ∞
  have hD : IsOpen D := hW.preimage hN.continuous
  apply a183SmoothMatrix
  intro i j
  have hLift := a183SmoothTangentRead hD N hN.contMDiffOn (S4StereographicMetric.basis k)
  exact ((hB i j).comp hLift (fun _ hx => hx)).contDiffOn

private abbrev a183Curv (A : Fin 4 → a183X → a183Mat) (i j : Fin 4) (x : a183X) : a183Mat :=
  fderiv ℝ (A j) x (S4StereographicMetric.basis i) -
    fderiv ℝ (A i) x (S4StereographicMetric.basis j) + A i x * A j x - A j x * A i x

theorem the_same_matrix_curvature_has_its_literal_gauge_conjugate : ExpectedActualType6 := by
  dsimp only [ExpectedActualType6]
  intro W A B g hW _hA hB hg hGauge i j x hx
  let G : a183X → a183Mat := fun x => g x
  let H : a183X → a183Mat := fun x => (((g x)⁻¹ : a183SU2) : a183Mat)
  let C : Fin 4 → a183X → a183Mat := fun l y =>
    G y * B l y * H y - fderiv ℝ G y (S4StereographicMetric.basis l) * H y
  have hH : ContDiffOn ℝ ∞ H W := by
    intro y hy
    have hG := (hg y hy).contDiffAt (hW.mem_nhds hy)
    apply ContDiffAt.contDiffWithinAt
    change ContDiffAt ℝ ∞ (fun z => ((g z : a183Mat).conjTranspose)) y
    refine contDiffAt_pi.2 fun l => contDiffAt_pi.2 fun m => ?_
    exact Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp y
      ((contDiffAt_pi.1 ((contDiffAt_pi.1 hG) m)) l)
  have hinv (y : a183X) (_hy : y ∈ W) : G y * H y = 1 ∧ H y * G y = 1 :=
    ⟨a183_su_inv_right (g y), a183_su_inv_left (g y)⟩
  have hc (l : Fin 4) : A l =ᶠ[𝓝 x] C l := by
    filter_upwards [hW.mem_nhds hx] with y hy
    exact hGauge l y hy
  have hConj := OriginalChernSimonsGaugeTransitionTransgression.the_original_chern_simons_transition_is_maurer_cartan_cubic_plus_exact
    W B G H hW hB hg hH hinv
  change a183Curv A i j x = G x * a183Curv B i j x * H x
  calc
    _ = a183Curv C i j x := by
      simp only [a183Curv, (hc i).fderiv_eq (𝕜 := ℝ), (hc j).fderiv_eq (𝕜 := ℝ), (hc i).eq_of_nhds, (hc j).eq_of_nhds]
    _ = _ := (hConj.2.2.1 x hx i j).2

private abbrev a183Norm (p : a183Sphere) : ℂ := Complex.mk (p.1 3) (p.1 4)
private abbrev a183Z (x : a183X) : ℂ := Complex.mk (x 2) (x 3)
private abbrev a183H (n : ℕ) (z : ℂ) : ℂ := (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ n
private abbrev a183H0 (n : ℕ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else z ^ n / ((‖z‖ ^ (n - 1) : ℝ) : ℂ)
private abbrev a183Q (n : ℕ) (x : a183X) : a183X :=
  !₂[x 0, x 1, (a183H n (a183Z x)).re, (a183H n (a183Z x)).im]
private abbrev a183D := S4StereographicMetric.conformalDensity
private abbrev a183Factor := S4StereographicMetric.conformalFactor
private abbrev a183Sigma := S4StereographicMetric.sphereMap

private theorem a183Z_as_mk (x : a183X) : (x 2 : ℂ) + (x 3 : ℂ) * Complex.I = a183Z x := by
  apply Complex.ext <;> simp [a183Z, Complex.mul_re, Complex.mul_im]

private theorem a183EqualH (n : ℕ) (hn : 0 < n) (z : ℂ) : a183H0 n z = a183H n z := by
  by_cases hz : z = 0
  · simp [hz, a183H0, a183H]
  let r : ℂ := ‖z‖
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [a183H0, if_neg hz, a183H, div_pow, Complex.ofReal_pow]
  change z ^ n / r ^ (n - 1) = r * (z ^ n / r ^ n)
  have he : r ^ n = r ^ (n - 1) * r := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ n from hn)]
    rw [pow_succ]
  rw [he]
  field_simp <;> ring

private theorem a183HScale (n : ℕ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    a183H n ((r : ℂ) * z) = (r : ℂ) * a183H n z := by
  have hm : ‖(r : ℂ) * z‖ = r * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [a183H, a183H, hm, Complex.ofReal_mul,
    mul_div_mul_left z (‖z‖ : ℂ) hr', mul_assoc]

private theorem a183HNorm (n : ℕ) (z : ℂ) : ‖a183H n z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz, a183H]
  · rw [a183H, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz), one_pow, mul_one]

private theorem a183Qbase (n : ℕ) :
    ContDiffOn ℝ ∞ (a183Q n) {x | a183Z x ≠ 0} ∧ ∀ x, ‖a183Q n x‖ = ‖x‖ := by
  simpa only [a183Z_as_mk] using
    OriginalRadiusPreservingAngularMapHasPositiveCoverJacobian.the_original_angular_map_has_its_positive_cover_jacobian.1 n

private theorem a183QDensity (n : ℕ) (x : a183X) : a183D (a183Q n x) = a183D x := by
  unfold a183D S4StereographicMetric.conformalDensity S4StereographicMetric.conformalFactor
    S4StereographicMetric.denominator
  rw [(a183Qbase n).2 x]

private def a183ChartInput (c : Bool) (x : a183X) : a183X :=
  if c then S4StereographicMetric.reflection x else x

private theorem a183ChartHeight (c : Bool) (x : a183X) :
    (a183Sigma c x).1 0 =
      if c then (‖x‖ ^ 2 - 1) / S4StereographicMetric.denominator x
      else (1 - ‖x‖ ^ 2) / S4StereographicMetric.denominator x := by
  cases c <;> rfl

private theorem a183ChartTail (c : Bool) (x : a183X) (i : Fin 4) :
    (a183Sigma c x).1 i.succ = a183Factor x * a183ChartInput c x i := by
  cases c
  · change (2 * x i) / S4StereographicMetric.denominator x =
      (2 / S4StereographicMetric.denominator x) * x i
    ring
  · change (2 * S4StereographicMetric.reflection x i) / S4StereographicMetric.denominator x =
      (2 / S4StereographicMetric.denominator x) * S4StereographicMetric.reflection x i
    ring

private theorem a183ChartNorm (c : Bool) (x : a183X) :
    a183Norm (a183Sigma c x) = (a183Factor x : ℂ) * a183Z x := by
  have hx2 : a183ChartInput c x 2 = x 2 := by cases c <;> rfl
  have hx3 : a183ChartInput c x 3 = x 3 := by cases c <;> rfl
  apply Complex.ext
  · change (a183Sigma c x).1 (2 : Fin 4).succ = ((a183Factor x : ℂ) * a183Z x).re
    rw [a183ChartTail, hx2]
    simp [a183Z, Complex.mul_re]
  · change (a183Sigma c x).1 (3 : Fin 4).succ = ((a183Factor x : ℂ) * a183Z x).im
    rw [a183ChartTail, hx3]
    simp [a183Z, Complex.mul_im]

private theorem a183SphereEq {p q : a183Sphere}
    (h0 : p.1 0 = q.1 0) (h1 : p.1 1 = q.1 1) (h2 : p.1 2 = q.1 2)
    (hN : a183Norm p = a183Norm q) : p = q := by
  apply Subtype.ext
  ext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact congrArg Complex.re hN
  · exact congrArg Complex.im hN

theorem the_same_native_angular_quotient_reads_as_the_existing_cover_in_both_charts :
    ExpectedActualType0 := by
  dsimp only [ExpectedActualType0]
  intro n hn q hT hN
  refine ⟨a183EqualH n hn, ?_, fun x => ⟨(a183Qbase n).2 x, a183QDensity n x⟩, ?_⟩
  · intro c x
    have hnQ := (a183Qbase n).2 x
    have hd : S4StereographicMetric.denominator (a183Q n x) = S4StereographicMetric.denominator x := by
      rw [S4StereographicMetric.denominator, S4StereographicMetric.denominator, hnQ]
    have hf : a183Factor (a183Q n x) = a183Factor x := by
      unfold a183Factor S4StereographicMetric.conformalFactor
      rw [hd]
    have hZ : a183Z (a183Q n x) = a183H n (a183Z x) := by apply Complex.ext <;> rfl
    have h0 := hT (a183Sigma c x) 0
    have h1 := hT (a183Sigma c x) 1
    have h2 := hT (a183Sigma c x) 2
    change (q (a183Sigma c x)).1 0 = (a183Sigma c x).1 0 at h0
    change (q (a183Sigma c x)).1 (0 : Fin 4).succ = (a183Sigma c x).1 (0 : Fin 4).succ at h1
    change (q (a183Sigma c x)).1 (1 : Fin 4).succ = (a183Sigma c x).1 (1 : Fin 4).succ at h2
    change q (a183Sigma c x) = a183Sigma c (a183Q n x)
    apply a183SphereEq
    · rw [h0, a183ChartHeight, a183ChartHeight, hnQ, hd]
    · calc
        _ = (a183Sigma c x).1 (1 : Fin 5) := h1
        _ = _ := by
          change (a183Sigma c x).1 (0 : Fin 4).succ = (a183Sigma c (a183Q n x)).1 (0 : Fin 4).succ
          rw [a183ChartTail, a183ChartTail, hf]
          congr 1
          cases c <;> rfl
    · calc
        _ = (a183Sigma c x).1 (2 : Fin 5) := h2
        _ = _ := by
          change (a183Sigma c x).1 (1 : Fin 4).succ = (a183Sigma c (a183Q n x)).1 (1 : Fin 4).succ
          rw [a183ChartTail, a183ChartTail, hf]
          congr 1
          cases c <;> rfl
    · have hn' : a183Norm (q (a183Sigma c x)) = a183H0 n (a183Norm (a183Sigma c x)) :=
        hN _
      rw [hn', a183EqualH n hn, a183ChartNorm, a183ChartNorm, hf,
        a183HScale n (S4StereographicMetric.conformalFactor_positive x), hZ]
  · intro p
    change a183Norm p ≠ 0 ↔ a183Norm (q p) ≠ 0
    have hp : a183Norm (q p) = a183H0 n (a183Norm p) := hN p
    rw [hp, a183EqualH n hn]
    calc
      a183Norm p ≠ 0 ↔ ‖a183Norm p‖ ≠ 0 := norm_ne_zero_iff.symm
      _ ↔ ‖a183H n (a183Norm p)‖ ≠ 0 := by rw [a183HNorm]
      _ ↔ _ := norm_ne_zero_iff

theorem the_same_regular_angular_map_has_its_positive_volume_factor :
    ExpectedActualType1 := by
  dsimp only [ExpectedActualType1]
  intro n hn
  change ContDiffOn ℝ ∞ (a183Q n) {x | a183Z x ≠ 0} ∧
    (∀ x ∈ {x | a183Z x ≠ 0}, LinearMap.det (fderiv ℝ (a183Q n) x).toLinearMap = (n : ℝ)) ∧
    ∀ x ∈ {x | a183Z x ≠ 0}, a183D (a183Q n x) * |LinearMap.det (fderiv ℝ (a183Q n) x).toLinearMap| = (n : ℝ) * a183D x
  have h := OriginalRadiusPreservingAngularMapHasPositiveCoverJacobian.the_original_angular_map_has_its_positive_cover_jacobian.2 n hn
  have hdet (x : a183X) (hx : a183Z x ≠ 0) :
      LinearMap.det (fderiv ℝ (a183Q n) x).toLinearMap = (n : ℝ) := by
    have hx' : (x 2 : ℂ) + (x 3 : ℂ) * Complex.I ≠ 0 := by simpa only [a183Z_as_mk] using hx
    have hj := h.2 x hx'
    simpa only [a183Z_as_mk] using hj.1.trans hj.2.1
  refine ⟨(a183Qbase n).1, hdet, ?_⟩
  intro x hx
  rw [hdet x hx, a183QDensity, abs_of_nonneg (Nat.cast_nonneg n), mul_comm]

private def a183NormalCLM : S4StereographicMetric.E5 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 5 => ℝ) 3) +
    Complex.I • (Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 5 => ℝ) 4))

private theorem a183NormalCLM_apply (x : S4StereographicMetric.E5) :
    a183NormalCLM x = Complex.mk (x 3) (x 4) := by
  apply Complex.ext <;> simp [a183NormalCLM, Complex.mul_re, Complex.mul_im]

private theorem a183NormalSmooth : ContMDiff a183I 𝓘(ℝ,ℂ) ∞ a183Norm := by
  letI : Fact (Module.finrank ℝ S4StereographicMetric.E5 = 4 + 1) := ⟨by simp [S4StereographicMetric.E5]⟩
  have h := a183NormalCLM.contDiff.contMDiff.comp
    (contMDiff_coe_sphere : ContMDiff a183I 𝓘(ℝ,S4StereographicMetric.E5) ∞ ((↑) : a183Sphere → S4StereographicMetric.E5))
  simpa only [Function.comp_def, a183NormalCLM_apply] using h

private abbrev a183Phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)
private abbrev a183K (ell : ℕ) (z : ℂ) : a183Mat := Matrix.diagonal ![z ^ (-(ell : ℤ)), z ^ (ell : ℤ)]
private abbrev a183KU (ell : ℕ) (t : ℝ) : a183SU2 :=
  KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover.deckGauge ell (Circle.exp t)
private abbrev a183Hg := KnotHolonomy.Analysis.SU2AngularConnection.H
private abbrev a183AngleDerivative (p : a183Sphere) (v : TangentSpace a183I p) :=
  (mvfderiv a183I a183Norm p v / a183Norm p).im
  
private theorem a183RegAxis (p : a183Sphere) (h : a183Norm p ≠ 0) :
    p ∈ (RoundS4CyclicGeometry.axis)ᶜ := by
  intro hp
  have hp' : p.1 3 = 0 ∧ p.1 4 = 0 := hp
  apply h
  apply Complex.ext
  · simpa [a183Norm] using hp'.1
  · simpa [a183Norm] using hp'.2

private theorem a183KPhase (n ell : ℕ) [NeZero n] (θ : ℝ) :
    a183K ell (a183Phase θ) = (a183KU ell θ : a183Mat) := by
  have hp : a183Phase θ ^ ell = Complex.exp ((ell : ℂ) * (θ : ℂ) * Complex.I) := by
    rw [a183Phase, ← Complex.exp_nat_mul, mul_assoc]
  have hn : a183Phase θ ^ (-(ell : ℤ)) = Complex.exp (-(ell : ℂ) * (θ : ℂ) * Complex.I) := by
    rw [_root_.zpow_neg, zpow_natCast, hp, ← Complex.exp_neg]
    congr 1
    ring
  rw [(OriginalCyclicSphereQuotientKeepsItsSameAngularConnection.the_actual_angular_untwisting_uses_its_same_deck_gauge_and_negative_generator n ell).1 θ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [a183K, Matrix.diagonal_apply, hn, zpow_natCast, hp]

private theorem a183KMatrixComm (ell : ℕ) (w : ℂ) :
    a183K ell w * a183Hg = a183Hg * a183K ell w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [a183K, a183Hg, KnotHolonomy.Analysis.SU2AngularConnection.H, Matrix.diagonal_apply,
      Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private theorem a183LogArgDerivative {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun t : ℂ => (Complex.log (t / z)).im)
      (Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ z⁻¹)) z := by
  let D : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ z⁻¹
  let f : ℂ → ℂ := fun t => t / z
  have hf : (D : ℂ → ℂ) = f := by
    funext t
    change z⁻¹ * t = t / z
    rw [div_eq_mul_inv, mul_comm]
  have hScale : HasFDerivAt f D z := hf ▸ D.hasFDerivAt
  have hOne : (1 : ℂ) ∈ Complex.slitPlane := by simp [Complex.slitPlane]
  have hval : f z = 1 := div_self hz
  have hLog : HasFDerivAt Complex.log (1 : ℂ →L[ℝ] ℂ) (f z) := by
    rw [hval]
    simpa using (Complex.hasStrictFDerivAt_log_real hOne).hasFDerivAt
  have hc := hLog.comp z hScale
  have hi := Complex.imCLM.hasFDerivAt.comp z hc
  have he : (1 : ℂ →L[ℝ] ℂ).comp D = D := by ext w <;> rfl
  rw [he] at hi
  exact hi

private theorem a183PolarRead (z : ℂ) : (‖z‖ : ℂ) * a183Phase z.arg = z :=
  Complex.norm_mul_exp_arg_mul_I z

private theorem a183PhaseAdd (θ ψ : ℝ) : a183Phase (θ + ψ) = a183Phase θ * a183Phase ψ := by
  unfold a183Phase
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem a183ArgPolar {z : ℂ} (hz : z ≠ 0) (t : ℂ) :
    (‖t‖ : ℂ) * a183Phase (z.arg + (t / z).arg) = t := by
  have hn : ‖z‖ * ‖t / z‖ = ‖t‖ := by
    rw [norm_div, mul_comm, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
  rw [a183PhaseAdd, ← hn, Complex.ofReal_mul]
  calc
    _ = ((‖z‖ : ℂ) * a183Phase z.arg) * ((‖t / z‖ : ℂ) * a183Phase (t / z).arg) := by ring
    _ = _ := by rw [a183PolarRead, a183PolarRead, mul_comm, div_mul_cancel₀ _ hz]

private theorem a183LocalPhase (p : a183Sphere) (hp : a183Norm p ≠ 0) :
    ∃ θ : a183Sphere → ℝ,
      (∀ v : TangentSpace a183I p, mvfderiv a183I θ p v = a183AngleDerivative p v) ∧
      MDifferentiableAt a183I 𝓘(ℝ,ℝ) θ p ∧
      ∀ᶠ y in 𝓝 p, a183Norm y / (‖a183Norm y‖ : ℂ) = a183Phase (θ y) := by
  let z := a183Norm p
  let f : ℂ → ℝ := fun t => z.arg + (Complex.log (t / z)).im
  let θ : a183Sphere → ℝ := f ∘ a183Norm
  let L := Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ z⁻¹)
  have hF : HasFDerivAt f L z := by
    change HasFDerivAt ((fun _ : ℂ => z.arg) + (fun t : ℂ => (Complex.log (t / z)).im)) L z
    simpa only [L, zero_add] using
      (hasFDerivAt_const z (c := z.arg)).add (a183LogArgDerivative hp)
  have hNorm := (a183NormalSmooth.contMDiffAt (x := p)).mdifferentiableAt (by simp)
  have h := hF.hasMFDerivAt.comp p hNorm.hasMFDerivAt
  refine ⟨θ, ?_, h.mdifferentiableAt, ?_⟩
  · intro v
    change mfderiv a183I 𝓘(ℝ,ℝ) θ p v = _
    rw [h.mfderiv]
    change (z⁻¹ * (show ℂ from mfderiv a183I 𝓘(ℝ,ℂ) a183Norm p v)).im =
      ((show ℂ from mfderiv a183I 𝓘(ℝ,ℂ) a183Norm p v) / z).im
    rw [div_eq_mul_inv, mul_comm]
  · have hpO : a183Norm p ∈ ({0}ᶜ : Set ℂ) := by simpa using hp
    filter_upwards [(isOpen_compl_singleton.preimage a183NormalSmooth.continuous).mem_nhds hpO] with y hy
    have hy' : a183Norm y ≠ 0 := by simpa using hy
    have hr : (‖a183Norm y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy')
    apply (div_eq_iff hr).mpr
    change a183Norm y =
      a183Phase (z.arg + (Complex.log (a183Norm y / z)).im) * (‖a183Norm y‖ : ℂ)
    rw [Complex.log_im, mul_comm, a183ArgPolar hp]

private theorem a183AngularMatrixRow (n ell : ℕ) [NeZero n]
    (p : a183Sphere) (hp : a183Norm p ≠ 0) (v : TangentSpace a183I p) :
    let k := fun y : a183Sphere => a183K ell (a183Norm y / (‖a183Norm y‖ : ℂ))
    (k p) * (k p).conjTranspose = 1 ∧ (k p).conjTranspose * (k p) = 1 ∧
    Matrix.of (fun i j : Fin 2 => mvfderiv a183I (fun y : a183Sphere => k y i j) p v) =
      (-(ell : ℝ) * a183AngleDerivative p v) • (k p * a183Hg) := by
  intro k
  obtain ⟨θ, hθv, hθ, hphase⟩ := a183LocalPhase p hp
  have heq : k =ᶠ[𝓝 p] fun y => (a183KU ell (θ y) : a183Mat) := by
    filter_upwards [hphase] with y hy
    change a183K ell (a183Norm y / (‖a183Norm y‖ : ℂ)) = _
    rw [hy, a183KPhase n ell]
  have he : k p = (a183KU ell (θ p) : a183Mat) := heq.eq_of_nhds
  have hinv :
      (k p).conjTranspose = (((a183KU ell (θ p))⁻¹ : a183SU2) : a183Mat) := by rw [he]; rfl
  refine ⟨by rw [hinv, he]; exact a183_su_inv_right _, by rw [hinv, he]; exact a183_su_inv_left _, ?_⟩
  have hk := (OriginalCyclicSphereQuotientKeepsItsSameAngularConnection.the_actual_angular_untwisting_uses_its_same_deck_gauge_and_negative_generator n ell).2.2.2 (θ p)
  ext i j
  have hkij := (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hk) i)) j
  have hm := hkij.hasFDerivAt.hasMFDerivAt.comp p hθ.hasMFDerivAt
  have hgerm : (fun y : a183Sphere => k y i j) =ᶠ[𝓝 p]
      (fun y : a183Sphere => (a183KU ell (θ y) : a183Mat) i j) := by
    filter_upwards [heq] with y hy using congrArg (fun A : a183Mat => A i j) hy
  change mvfderiv a183I (fun y => k y i j) p v = _
  have hSame : mvfderiv a183I (fun y => k y i j) p v =
      mvfderiv a183I ((fun t => (a183KU ell t : a183Mat) i j) ∘ θ) p v := by
    exact DFunLike.congr_fun (hgerm.mfderiv_eq (I := a183I) (I' := 𝓘(ℝ,ℂ))) v
  rw [hSame, mvfderiv_comp_apply p hkij.hasFDerivAt.hasMFDerivAt.mdifferentiableAt hθ v,
    mvfderiv_eq_fderiv, hkij.hasFDerivAt.fderiv]
  change (mvfderiv a183I θ p v) •
      (((-(ell : ℝ)) • (((a183KU ell (θ p) : a183Mat) * a183Hg))) : a183Mat) i j =
    ((-(ell : ℝ) * a183AngleDerivative p v) • (k p * a183Hg)) i j
  rw [← he, hθv, ← Matrix.smul_apply, smul_smul, mul_comm (a183AngleDerivative p v)]

theorem the_same_signed_angular_row_gives_the_actual_native_killing_read :
    ExpectedActualType4 := by
  dsimp only [ExpectedActualType4]
  intro n hn q hT hN ell W A B hW hLaw p hp v
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let k : a183Sphere → a183Mat := fun y => a183K ell (a183Norm y / (‖a183Norm y‖ : ℂ))
  let dk : a183Mat := Matrix.of (fun i j : Fin 2 => mvfderiv a183I (fun y => k y i j) p v)
  have hreg : a183Norm p ≠ 0 := hW hp
  obtain ⟨hGG, _hGG', hDer⟩ := a183AngularMatrixRow n ell p hreg v
  change k p * (k p).conjTranspose = 1 at hGG
  change dk = (-(ell : ℝ) * a183AngleDerivative p v) • (k p * a183Hg) at hDer
  have hHn (y : a183Sphere) : a183Norm (q y) = a183H0 n (a183Norm y) := hN y
  have hAngRow :=
    OriginalCyclicSphereQuotientKeepsItsSameAngularConnection.the_same_sphere_quotient_has_its_regular_inverse_derivative_and_angle_row n q hT hHn
  have hAng :
      a183AngleDerivative (q p) (mfderiv a183I a183I q p v) =
        (n : ℝ) * a183AngleDerivative p v :=
    hAngRow.2.2 p (a183RegAxis p hreg) v
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hScale : ((ell : ℝ) / n) * a183AngleDerivative (q p) (mfderiv a183I a183I q p v) =
      (ell : ℝ) * a183AngleDerivative p v := by
    rw [hAng, ← mul_assoc, div_mul_cancel₀ _ hnR]
  have hK : k p * a183Hg = a183Hg * k p := a183KMatrixComm ell _
  have hKG : k p * a183Hg * (k p).conjTranspose = a183Hg := by
    rw [hK, mul_assoc, hGG, mul_one]
  have hA (M : a183Mat) : k p * ((k p).conjTranspose * M * k p) * (k p).conjTranspose = M := by
    calc
      _ = (k p * (k p).conjTranspose) * M * (k p * (k p).conjTranspose) := by
        simp only [mul_assoc]
      _ = _ := by rw [hGG, one_mul, mul_one]
  have hBg :
      B (q p) (mfderiv a183I a183I q p v) =
        (k p).conjTranspose * A p v * k p -
          (((ell : ℝ) / n) * a183AngleDerivative (q p) (mfderiv a183I a183I q p v)) • a183Hg :=
    hLaw p hp v
  change A p v = k p * B (q p) (mfderiv a183I a183I q p v) * (k p).conjTranspose -
    dk * (k p).conjTranspose
  rw [hBg, hScale, mul_sub, sub_mul, hA, mul_smul_comm, smul_mul_assoc, hKG]
  rw [hDer, smul_mul_assoc, hKG, neg_mul, neg_smul, sub_neg_eq_add, sub_add_cancel]

private abbrev d183S := S4StereographicMetric.S4
private abbrev d183X := S4StereographicMetric.E4
private abbrev d183I := 𝓡 4
private abbrev d183M := Matrix (Fin 2) (Fin 2) ℂ
private abbrev d183G := KnotHolonomy.Analysis.SU2BoundaryPlane.SU2
private abbrev d183z (x : d183X) := Complex.mk (x 2) (x 3)
private abbrev d183n (p : d183S) := Complex.mk (p.1 3) (p.1 4)
private abbrev d183R : Set d183X := {x | d183z x ≠ 0}
private abbrev d183O : Set d183S := {p | d183n p ≠ 0}
private abbrev d183H (ν : ℕ) (z : ℂ) := (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ ν
private abbrev d183H0 (ν : ℕ) (z : ℂ) :=
  if z = 0 then 0 else z ^ ν / ((‖z‖ ^ (ν - 1) : ℝ) : ℂ)
private abbrev d183Q (ν : ℕ) (x : d183X) : d183X :=
  !₂[x 0,x 1,(d183H ν (d183z x)).re,(d183H ν (d183z x)).im]
private abbrev d183σ := S4StereographicMetric.sphereMap
private abbrev d183ρ (c : Bool) : OpenPartialHomeomorph d183S d183X :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH else RoundS4CyclicGeometry.chartZeroOPH
private abbrev d183δ := S4StereographicMetric.conformalDensity
private abbrev d183b := S4StereographicMetric.basis
private abbrev d183Cov := (p : d183S) → TangentSpace d183I p →L[ℝ] d183M
private abbrev d183Form := Fin 4 → d183X → d183M
private abbrev d183F (A : d183Form) (i j : Fin 4) (x : d183X) :=
  fderiv ℝ (A j) x (d183b i) - fderiv ℝ (A i) x (d183b j) + A i x * A j x - A j x * A i x
private abbrev d183W (F : Fin 4 → Fin 4 → d183M) :=
  (2 : ℂ) * Matrix.trace (F 0 1 * F 2 3 - F 0 2 * F 1 3 + F 0 3 * F 1 2)
private abbrev d183C (A : d183Form) (x : d183X) := d183W (fun i j => d183F A i j x)
private abbrev d183Coord (B : d183Cov) (c : Bool) (i : Fin 4) (x : d183X) :=
  B (d183σ c x) (S4StereographicMetric.nativeTangent c x (d183b i))

private theorem d183_mk_add (r s : ℝ) : Complex.mk r s = (r : ℂ) + (s : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

private abbrev d183zAdd (x : d183X) : ℂ := (x 2 : ℂ) + (x 3 : ℂ) * Complex.I
private abbrev d183nAdd (p : d183S) : ℂ := (p.1 3 : ℂ) + (p.1 4 : ℂ) * Complex.I

private theorem d183_R_eq : d183R = {x : d183X | d183zAdd x ≠ 0} := by
  ext x
  change Complex.mk (x 2) (x 3) ≠ 0 ↔ (x 2 : ℂ) + (x 3 : ℂ) * Complex.I ≠ 0
  rw [d183_mk_add]

private theorem d183_O_eq : d183O = {p : d183S | d183nAdd p ≠ 0} := by
  ext p
  change Complex.mk (p.1 3) (p.1 4) ≠ 0 ↔ (p.1 3 : ℂ) + (p.1 4 : ℂ) * Complex.I ≠ 0
  rw [d183_mk_add]

private theorem d183_open_reg : IsOpen d183R := by
  rw [d183_R_eq]
  exact OriginalNativeConnectionReadbackInActualPhysicalCharts.the_original_native_connection_reads_in_its_actual_physical_charts.{0}.1

private theorem d183_open_sph : IsOpen d183O := by
  rw [d183_O_eq]
  exact OriginalNativeConnectionReadbackInActualPhysicalCharts.the_original_native_connection_reads_in_its_actual_physical_charts.{0}.2.1

private theorem d183_chart_reg (c : Bool) (x : d183X) : d183σ c x ∈ d183O ↔ x ∈ d183R := by
  have h : (d183σ c) ⁻¹' {p : d183S | d183nAdd p ≠ 0} = {x : d183X | d183zAdd x ≠ 0} :=
    OriginalNativeConnectionReadbackInActualPhysicalCharts.the_original_native_connection_reads_in_its_actual_physical_charts.{0}.2.2.1 c
  change x ∈ (d183σ c) ⁻¹' d183O ↔ x ∈ d183R
  rw [d183_O_eq, d183_R_eq, h]

private theorem d183_chart_inv (c : Bool) (p : d183S) (hp : p ∈ d183O) :
    d183ρ c p ∈ d183R ∧ d183σ c (d183ρ c p) = p ∧ ContMDiffAt d183I 𝓘(ℝ,d183X) ∞ (d183ρ c) p := by
  have hp' : p ∈ {p : d183S | d183nAdd p ≠ 0} := by
    rw [← d183_O_eq]
    exact hp
  rw [d183_R_eq]
  exact (OriginalNativeConnectionReadbackInActualPhysicalCharts.the_original_native_connection_reads_in_its_actual_physical_charts.{0}.2.2.2.1 c p hp').2

private theorem d183_chart_left (c : Bool) (x : d183X) : d183ρ c (d183σ c x) = x := by
  cases c
  · change RoundS4CyclicGeometry.chartZeroOPH (S4StereographicMetric.sphereMap false x) = x
    rw [← S4StereographicTransitionPositive.actual_chart_transition.1]
    exact RoundS4CyclicGeometry.chartZero_inverse x
  · change RoundS4CyclicGeometry.chartInfinityOPH (S4StereographicMetric.sphereMap true x) = x
    rw [← S4StereographicTransitionPositive.actual_chart_transition.2.1]
    exact RoundS4CyclicGeometry.chartInfinity_inverse x

private theorem d183_planarIFT (ν : ℕ) (hν : 0 < ν) (x : d183X) (hx : x ∈ d183R) :
    ∃ e : OpenPartialHomeomorph d183X d183X, (e : d183X → d183X) = d183Q ν ∧ x ∈ e.source ∧
      ContDiffAt ℝ ∞ e.symm (d183Q ν x) := by
  have hvol := the_same_regular_angular_map_has_its_positive_volume_factor ν hν
  have hs : ContDiffAt ℝ ∞ (d183Q ν) x := hvol.1.contDiffAt (d183_open_reg.mem_nhds hx)
  let D : d183X →L[ℝ] d183X := fderiv ℝ (d183Q ν) x
  have hn : LinearMap.det D.toLinearMap ≠ 0 := by
    change LinearMap.det (fderiv ℝ (d183Q ν) x).toLinearMap ≠ 0
    rw [hvol.2.1 x hx]
    exact_mod_cast hν.ne'
  let L : d183X ≃ₗ[ℝ] d183X := D.toLinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hn)
  let J : d183X ≃L[ℝ] d183X := L.toContinuousLinearEquiv
  have hL (v : d183X) : L v = D v :=
    LinearMap.equivOfIsUnitDet_apply (isUnit_iff_ne_zero.mpr hn) v
  have hJ : (J : d183X →L[ℝ] d183X) = D := ContinuousLinearMap.ext hL
  have hd : HasFDerivAt (d183Q ν) (J : d183X →L[ℝ] d183X) x := by
    rw [hJ]
    exact hs.differentiableAt (by simp) |>.hasFDerivAt
  let e := hs.toOpenPartialHomeomorph (d183Q ν) hd (by simp)
  have hOne : (e : d183X → d183X) = d183Q ν := rfl
  refine ⟨e, hOne, hs.mem_toOpenPartialHomeomorph_source hd (by simp), ?_⟩
  change ContDiffAt ℝ ∞ (hs.localInverse hd (by simp)) (d183Q ν x)
  exact hs.to_localInverse hd (by simp)

private theorem d183_open_image (ν : ℕ) (hν : 0 < ν) (W : Set d183X) (hW : IsOpen W)
    (hReg : W ⊆ d183R) : IsOpen (d183Q ν '' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨x,hx,rfl⟩
  obtain ⟨e,he,hxe,_⟩ := d183_planarIFT ν hν x (hReg hx)
  have ho := e.isOpen_image_source_inter hW
  have ht : d183Q ν x ∈ e '' (e.source ∩ W) :=
    ⟨x, ⟨hxe,hx⟩, congrFun he x⟩
  exact mem_of_superset (ho.mem_nhds ht) (by rw [he]; exact image_mono inter_subset_right)

private def d183Adj : d183M →L[ℝ] d183M :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r M => by ext a b; simp [Matrix.conjTranspose_apply] }

private abbrev d183GaugePull (ν : ℕ) (B : d183Form) (g : d183X → d183G) : d183Form :=
  fun i x => (g x : d183M) * (∑ j : Fin 4, ((fderiv ℝ (d183Q ν) x (d183b i)) j) • B j (d183Q ν x)) *
    (((g x)⁻¹ : d183G) : d183M) -
      fderiv ℝ (fun y => (g y : d183M)) x (d183b i) * (((g x)⁻¹ : d183G) : d183M)

private theorem d183_coeff_germ {W : Set d183X} (hW : IsOpen W) {A C : d183Form}
    (hRow : ∀ i x, x ∈ W → A i x = C i x) {x : d183X} (hx : x ∈ W) :
    d183C A x = d183C C x := by
  have hEq (i : Fin 4) : A i =ᶠ[𝓝 x] C i := by
    filter_upwards [hW.mem_nhds hx] with y hy
    exact hRow i y hy
  have hF (i j : Fin 4) : d183F A i j x = d183F C i j x := by
    simp only [d183F]
    rw [(hEq i).fderiv_eq (𝕜 := ℝ), (hEq j).fderiv_eq (𝕜 := ℝ), hRow i x hx, hRow j x hx]
  simp only [d183C, hF]

theorem the_same_regular_coarse_curvature_wedge_reads_through_the_positive_angular_map :
    ExpectedActualType8 := by
  dsimp only [ExpectedActualType8]
  intro ν hν W A B g hW hReg _hA hB hg hRow x hx
  have hVol := the_same_regular_angular_map_has_its_positive_volume_factor ν hν
  have hV := d183_open_image ν hν W hW hReg
  have hh : ContDiffOn ℝ ∞ (fun y => (((g y)⁻¹ : d183G) : d183M)) W :=
    d183Adj.contDiff.comp_contDiffOn hg
  have hInv (y : d183X) (_ : y ∈ W) :
      (g y : d183M) * (((g y)⁻¹ : d183G) : d183M) = 1 ∧
        (((g y)⁻¹ : d183G) : d183M) * (g y : d183M) = 1 := by
    constructor
    · change ((g y * (g y)⁻¹ : d183G) : d183M) = 1
      simp
    · change (((g y)⁻¹ * g y : d183G) : d183M) = 1
      simp
  have hPull :=
    (OriginalCurvatureSquarePullsBackByItsActualOrientedDeterminant.the_original_curvature_square_pulls_back_by_its_actual_oriented_determinant
      W (d183Q ν '' W) (d183Q ν) B (fun y => (g y : d183M))
      (fun y => (((g y)⁻¹ : d183G) : d183M)) hW hV
      (fun y hy => ⟨y,hy,rfl⟩) (hVol.1.mono hReg) hB hg hh hInv).2.2.2
  have hc : d183C (d183GaugePull ν B g) x =
      ((LinearMap.det (fderiv ℝ (d183Q ν) x).toLinearMap : ℝ) : ℂ) * d183C B (d183Q ν x) := hPull x hx
  change d183C A x = (ν : ℂ) * d183C B (d183Q ν x)
  rw [d183_coeff_germ hW (C := d183GaugePull ν B g) hRow hx, hc, hVol.2.1 x (hReg hx), Complex.ofReal_natCast]

private theorem d183_sphere_same_coords (p q : d183S)
    (hT : ∀ j : Fin 3, p.1 (Fin.castLE (by decide : 3 ≤ 5) j) = q.1 (Fin.castLE (by decide : 3 ≤ 5) j))
    (hN : d183n p = d183n q) : p = q := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · exact hT 0
  · exact hT 1
  · exact hT 2
  · exact congrArg Complex.re hN
  · exact congrArg Complex.im hN

private abbrev d183Tangential (q : d183S → d183S) : Prop :=
  ∀ p (j : Fin 3), (q p).1 (Fin.castLE (by decide : 3 ≤ 5) j) =
    p.1 (Fin.castLE (by decide : 3 ≤ 5) j)

private theorem d183_surj (ν : ℕ) (hν : 0 < ν) (q : d183S → d183S)
    (ht : d183Tangential q) (hn : ∀ p, d183n (q p) = d183H0 ν (d183n p)) :
    Function.Surjective q := by
  letI : NeZero ν := ⟨hν.ne'⟩
  obtain ⟨q', ht', hn', hquot, _⟩ :=
    OriginalCyclicSphereQuotientKeepsItsSameAngularConnection.the_actual_cyclic_sphere_quotient_has_its_same_radius_preserving_map ν
  have he : q = q' := by
    funext p
    exact d183_sphere_same_coords (q p) (q' p) (fun j => (ht p j).trans ((ht' p j).symm))
      ((hn p).trans (hn' p).symm)
  rw [he]
  exact hquot.surjective

private theorem d183_reg_section (ν : ℕ) (hν : 0 < ν) (q : d183S → d183S)
    (ht : d183Tangential q) (hn : ∀ p, d183n (q p) = d183H0 ν (d183n p))
    {y : d183S} (hy : y ∈ d183O) :
    ∃ s : d183S → d183S, s y ∈ d183O ∧ ContMDiffAt d183I d183I ∞ s y ∧
      ∀ᶠ z in 𝓝 y, s z ∈ d183O ∧ q (s z) = z := by
  have hBase := the_same_native_angular_quotient_reads_as_the_existing_cover_in_both_charts ν hν q ht hn
  obtain ⟨p,hp⟩ := d183_surj ν hν q ht hn y
  have hpO : p ∈ d183O := (hBase.2.2.2 p).mpr (hp.symm ▸ hy)
  let x := d183ρ false p
  obtain ⟨hx,hxp,_⟩ := d183_chart_inv false p hpO
  obtain ⟨e,he,hxe,hInv⟩ := d183_planarIFT ν hν x hx
  have hCover : ∀ (c : Bool) (x : d183X), q (d183σ c x) = d183σ c (d183Q ν x) :=
    hBase.2.1
  have hxyz : d183σ false (d183Q ν x) = y :=
    (hCover false x).symm.trans ((congrArg q hxp).trans hp)
  have hxy : d183ρ false y = d183Q ν x :=
    (congrArg (d183ρ false) hxyz).symm.trans (d183_chart_left false (d183Q ν x))
  have hE : e.symm (d183ρ false y) = x := by
    rw [hxy, ← congrFun he x]
    exact e.left_inv hxe
  let s : d183S → d183S := fun z => d183σ false (e.symm (d183ρ false z))
  have hs0 : s y = p := by
    change d183σ false (e.symm (d183ρ false y)) = p
    rw [hE]
    exact hxp
  have hρ := (d183_chart_inv false y hy).2.2
  have hInv' : ContDiffAt ℝ ∞ e.symm (d183ρ false y) := hxy.symm ▸ hInv
  have hs : ContMDiffAt d183I d183I ∞ s y :=
    (S4StereographicMetric.sphereMap_smooth false ∞).contMDiffAt.comp y
      (hInv'.comp_contMDiffAt hρ)
  have hTgt : d183ρ false y ∈ e.target := by
    rw [hxy, ← congrFun he x]
    exact e.map_source hxe
  refine ⟨s, hs0.symm ▸ hpO, hs, ?_⟩
  have hev1 : ∀ᶠ z in 𝓝 y, s z ∈ d183O := hs.continuousAt (d183_open_sph.mem_nhds (hs0.symm ▸ hpO))
  have hev2 : ∀ᶠ z in 𝓝 y, d183ρ false z ∈ e.target := hρ.continuousAt (e.open_target.mem_nhds hTgt)
  filter_upwards [hev1,hev2,d183_open_sph.mem_nhds hy] with z hz hez hOz
  refine ⟨hz, ?_⟩
  change q (d183σ false (e.symm (d183ρ false z))) = z
  rw [hCover, ← he, e.right_inv hez]
  exact (d183_chart_inv false z hOz).2.1

theorem the_same_invariant_upstairs_density_has_one_smooth_regular_descent : ExpectedActualType9 := by
  classical
  dsimp only [ExpectedActualType9]
  intro ν hν q ht hn up hUp hFib
  have hBase := the_same_native_angular_quotient_reads_as_the_existing_cover_in_both_charts ν hν q ht hn
  have hν' : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  let p0 : d183S → d183S := fun y => Classical.choose (d183_surj ν hν q ht hn y)
  have hq0 (y : d183S) : q (p0 y) = y := Classical.choose_spec (d183_surj ν hν q ht hn y)
  have hp0 (y : d183S) (hy : y ∈ d183O) : p0 y ∈ d183O := by
    apply (hBase.2.2.2 (p0 y)).mpr
    rwa [hq0]
  let down : d183S → ℂ := fun y => if y ∈ d183O then up (p0 y) / (ν : ℂ) else 0
  have hZero (y : d183S) (hy : y ∉ d183O) : down y = 0 := if_neg hy
  have hIm (p : d183S) (hp : p ∈ d183O) : up p = (ν : ℂ) * down (q p) := by
    have hq := (hBase.2.2.2 p).mp hp
    change up p = (ν : ℂ) * (if q p ∈ d183O then up (p0 (q p)) / (ν : ℂ) else 0)
    rw [if_pos hq, hFib p hp _ (hp0 _ hq) (hq0 _).symm]
    rw [mul_comm (ν : ℂ), div_mul_cancel₀ _ hν']
  have hSmooth : ContMDiffOn d183I 𝓘(ℝ,ℂ) ∞ down d183O := by
    intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    obtain ⟨s,hsO,hs,hev⟩ := d183_reg_section ν hν q ht hn hy
    have hA := (hUp.contMDiffAt (d183_open_sph.mem_nhds hsO)).comp y hs
    have hB : ContMDiffAt d183I 𝓘(ℝ,ℂ) ∞ (fun z => up (s z) / (ν : ℂ)) y := by
      let L := ContinuousLinearMap.mul ℝ ℂ (ν : ℂ)⁻¹
      have hL : ContDiff ℝ ∞ L := L.contDiff
      have hEq : (fun z : d183S => L (up (s z))) = (fun z => up (s z) / (ν : ℂ)) := by
        funext z
        change (ν : ℂ)⁻¹ * up (s z) = up (s z) / (ν : ℂ)
        rw [div_eq_mul_inv, mul_comm]
      exact hEq ▸ hL.comp_contMDiffAt hA
    apply hB.congr_of_eventuallyEq
    filter_upwards [hev,d183_open_sph.mem_nhds hy] with z hz hzO
    change (if z ∈ d183O then up (p0 z) / (ν : ℂ) else 0) = up (s z) / (ν : ℂ)
    have hz' : z ∈ d183O := hzO
    have hSel : (if z ∈ d183O then up (p0 z) / (ν : ℂ) else 0) = up (p0 z) / (ν : ℂ) := if_pos hz'
    have hSame := hFib (p0 z) (hp0 z hz') (s z) hz.1 ((hq0 z).trans hz.2.symm)
    exact hSel.trans (congrArg (fun w : ℂ => w / (ν : ℂ)) hSame)
  refine ⟨down,hSmooth,hZero,hIm,?_⟩
  intro other hOther hRead
  funext y
  by_cases hy : y ∈ d183O
  · have hs := hRead (p0 y) (hp0 y hy)
    have ht' := hIm (p0 y) (hp0 y hy)
    rw [hq0] at hs ht'
    exact mul_left_cancel₀ hν' (hs.symm.trans ht')
  · exact (hOther y hy).trans (hZero y hy).symm

theorem the_same_coarse_curvature_coefficients_give_the_original_physical_density_read :
    ExpectedActualType10 := by
  dsimp only [ExpectedActualType10]
  intro ν hν q ht hn U B up down hRead hCoeff c j y hy hyU
  have hBase := the_same_native_angular_quotient_reads_as_the_existing_cover_in_both_charts ν hν q ht hn
  have hν' : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  obtain ⟨p,hpU,hpEq⟩ := hyU
  have hpO : p ∈ d183O := (hBase.2.2.2 p).mpr (by
    rw [hpEq]
    exact (d183_chart_reg c y).mpr hy)
  let x := d183ρ c p
  obtain ⟨hx,hxp,_⟩ := d183_chart_inv c p hpO
  have hCover : ∀ (c : Bool) (x : d183X), q (d183σ c x) = d183σ c (d183Q ν x) :=
    hBase.2.1
  have hxy' : d183σ c (d183Q ν x) = d183σ c y :=
    (hCover c x).symm.trans ((congrArg q hxp).trans hpEq)
  have hxy : d183Q ν x = y := by
    have h := congrArg (d183ρ c) hxy'
    simpa only [d183_chart_left] using h
  have hWeight : d183δ y = d183δ x := hxy ▸ (hBase.2.2.1 x).2
  have hxU : d183σ c x ∈ U j := hxp.symm ▸ hpU
  have he : (ν : ℂ) * d183C (d183Coord (B j) c) (d183Q ν x) =
      (d183δ x : ℂ) * up (d183σ c x) := hCoeff c j x hx hxU
  rw [hxy, hxp, hRead p hpO, hpEq, ← hWeight] at he
  change d183C (d183Coord (B j) c) y = (d183δ y : ℂ) * down (d183σ c y)
  apply mul_left_cancel₀ hν'
  exact he.trans (by ring)

private theorem d183_measurable {down : d183S → ℂ}
    (hSmooth : ContMDiffOn d183I 𝓘(ℝ,ℂ) ∞ down d183O)
    (hZero : ∀ p, p ∉ d183O → down p = 0) :
    letI : MeasurableSpace d183S := S4RoundVolume.borelMeasurableSpace
    Measurable down := by
  letI : MeasurableSpace d183S := S4RoundVolume.borelMeasurableSpace
  letI : BorelSpace d183S := S4RoundVolume.borelSpace
  refine measurable_of_restrict_of_restrict_compl d183_open_sph.measurableSet
    ((continuousOn_iff_continuous_domRestrict.mp hSmooth.continuousOn).measurable) ?_
  have he : (d183Oᶜ).domRestrict down = fun _ => (0 : ℂ) :=
    funext fun p => hZero p p.2
  rw [he]
  exact measurable_const

theorem the_same_regular_density_reads_are_ready_for_the_cover_charge_integral :
    ExpectedActualType11 := by
  dsimp only [ExpectedActualType11]
  intro ν hν q ht hn U B up hs hInv hRead
  obtain ⟨down,hS,hZero,hValue,_⟩ :=
    the_same_invariant_upstairs_density_has_one_smooth_regular_descent ν hν q ht hn up hs hInv
  exact ⟨down,hS,d183_measurable hS hZero,hZero,hValue,
    the_same_coarse_curvature_coefficients_give_the_original_physical_density_read
      ν hν q ht hn U B up down hValue hRead⟩

end KnotHolonomy.ProofExecution20261113.OriginalAngularDescentKeepsItsSameNativeChernDensity
