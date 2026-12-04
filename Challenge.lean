module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section

set_option maxSynthPendingDepth 3

namespace Mathoverflow506075

abbrev ComplexProj (n : ℕ) : Type :=
  Quotient (projectivizationSetoid ℂ (Fin n → ℂ))

noncomputable def projMk {n : ℕ} (v : Fin n → ℂ) (hv : v ≠ 0) : ComplexProj n :=
  Quotient.mk (projectivizationSetoid ℂ (Fin n → ℂ)) ⟨v, hv⟩

def IsProjectiveAlgebraic {n : ℕ} (C : Set (ComplexProj n)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin n) ℂ),
    (∀ P ∈ S, ∃ k : ℕ, P.IsHomogeneous k) ∧
    C = {p : ComplexProj n | ∀ (v : Fin n → ℂ) (hv : v ≠ 0),
      projMk v hv = p → ∀ P ∈ S, MvPolynomial.eval v P = 0}

def IsHolomorphicCurveChart {n : ℕ} (C : Set (ComplexProj n)) (p : ComplexProj n)
    (V : Set ℂ) (γ : ℂ → Fin n → ℂ) : Prop :=
  IsOpen V ∧ DifferentiableOn ℂ γ V ∧
    ∃ (h0 : (0 : ℂ) ∈ V) (hγ : ∀ z ∈ V, γ z ≠ 0),
      projMk (γ 0) (hγ 0 h0) = p ∧
      (∀ z ∈ V, ¬ ∃ c : ℂ, deriv γ z = c • γ z) ∧
      ∃ U : Set (ComplexProj n), IsOpen U ∧
        Set.InjOn (fun z : V => projMk (γ z.1) (hγ z.1 z.2)) Set.univ ∧
        Set.range (fun z : V => projMk (γ z.1) (hγ z.1 z.2)) = C ∩ U ∧
        ∀ W : Set ℂ, IsOpen W → W ⊆ V →
          ∃ U' : Set (ComplexProj n), IsOpen U' ∧
            (fun z : V => projMk (γ z.1) (hγ z.1 z.2)) '' {z : V | z.1 ∈ W} = C ∩ U'

def IsSmoothComplexProjectiveCurve (C : Set (ComplexProj 4)) : Prop :=
  IsProjectiveAlgebraic C ∧ IsConnected C ∧ IsCompact C ∧
    ∀ p ∈ C, ∃ (V : Set ℂ) (γ : ℂ → Fin 4 → ℂ), IsHolomorphicCurveChart C p V γ

def standardContactForm (z w : Fin 4 → ℂ) : ℂ :=
  z 0 * w 1 - z 1 * w 0 + z 2 * w 3 - z 3 * w 2

def IsLegendrianCurve (C : Set (ComplexProj 4)) : Prop :=
  IsSmoothComplexProjectiveCurve C ∧
    ∀ p ∈ C, ∀ (V : Set ℂ) (γ : ℂ → Fin 4 → ℂ),
      IsHolomorphicCurveChart C p V γ → standardContactForm (γ 0) (deriv γ 0) = 0

def projHyperplane (a : Fin 4 → ℂ) : Set (ComplexProj 4) :=
  {p : ComplexProj 4 | ∀ (v : Fin 4 → ℂ) (hv : v ≠ 0),
    projMk v hv = p → ∑ i : Fin 4, a i * v i = 0}

def IsTransverseHyperplane (C : Set (ComplexProj 4)) (a : Fin 4 → ℂ) : Prop :=
  a ≠ 0 ∧ ∀ p ∈ C ∩ projHyperplane a, ∀ (V : Set ℂ) (γ : ℂ → Fin 4 → ℂ),
    IsHolomorphicCurveChart C p V γ → ∑ i : Fin 4, a i * deriv γ 0 i ≠ 0

def HasCurveDegree (C : Set (ComplexProj 4)) (d : ℕ) : Prop :=
  (∃ a : Fin 4 → ℂ, IsTransverseHyperplane C a) ∧
    ∀ a : Fin 4 → ℂ, IsTransverseHyperplane C a →
      ∃ F : Finset (ComplexProj 4),
        (F : Set (ComplexProj 4)) = C ∩ projHyperplane a ∧ F.card = d

def IsHolomorphicMapToP1 (C : Set (ComplexProj 4))
    (f : ComplexProj 4 → ComplexProj 2) : Prop :=
  ∀ p ∈ C, ∀ (V : Set ℂ) (γ : ℂ → Fin 4 → ℂ), IsHolomorphicCurveChart C p V γ →
    ∃ (W : Set ℂ) (φ : ℂ → Fin 2 → ℂ),
      IsOpen W ∧ (0 : ℂ) ∈ W ∧ W ⊆ V ∧ DifferentiableOn ℂ φ W ∧
      ∃ (hγ : ∀ z ∈ W, γ z ≠ 0) (hφ : ∀ z ∈ W, φ z ≠ 0),
        ∀ (z : ℂ) (hz : z ∈ W),
          f (projMk (γ z) (hγ z hz)) = projMk (φ z) (hφ z hz)

def HasLocalMultiplicity (C : Set (ComplexProj 4)) (f : ComplexProj 4 → ComplexProj 2)
    (p : ComplexProj 4) (e : ℕ) : Prop :=
  1 ≤ e ∧ ∀ (V : Set ℂ) (γ : ℂ → Fin 4 → ℂ), IsHolomorphicCurveChart C p V γ →
    ∀ (W : Set ℂ) (φ : ℂ → Fin 2 → ℂ),
      IsOpen W → (0 : ℂ) ∈ W → W ⊆ V → DifferentiableOn ℂ φ W →
      ∀ (hγ : ∀ z ∈ W, γ z ≠ 0) (hφ : ∀ z ∈ W, φ z ≠ 0),
        (∀ (z : ℂ) (hz : z ∈ W),
          f (projMk (γ z) (hγ z hz)) = projMk (φ z) (hφ z hz)) →
        analyticOrderAt (fun z : ℂ => φ 0 0 * φ z 1 - φ 0 1 * φ z 0) 0 = (e : ℕ∞)

def HasMapDegreeToP1 (C : Set (ComplexProj 4)) (f : ComplexProj 4 → ComplexProj 2)
    (m : ℕ) : Prop :=
  IsHolomorphicMapToP1 C f ∧
    (∃ e : ComplexProj 4 → ℕ, ∀ p ∈ C, HasLocalMultiplicity C f p (e p)) ∧
    ∀ (q : ComplexProj 2) (e : ComplexProj 4 → ℕ),
      (∀ p ∈ C, HasLocalMultiplicity C f p (e p)) →
      ∃ F : Finset (ComplexProj 4),
        (F : Set (ComplexProj 4)) = {p ∈ C | f p = q} ∧ (∑ p ∈ F, e p) = m

def HasCurveGenus (C : Set (ComplexProj 4)) (g : ℕ) : Prop :=
  (∃ (f : ComplexProj 4 → ComplexProj 2) (m : ℕ), 1 ≤ m ∧ HasMapDegreeToP1 C f m) ∧
    ∀ (f : ComplexProj 4 → ComplexProj 2) (m : ℕ) (e : ComplexProj 4 → ℕ),
      1 ≤ m → HasMapDegreeToP1 C f m →
      (∀ p ∈ C, HasLocalMultiplicity C f p (e p)) →
      ∃ F : Finset (ComplexProj 4),
        (F : Set (ComplexProj 4)) = {p ∈ C | 1 < e p} ∧
        (∑ p ∈ F, ((e p : ℤ) - 1)) = 2 * (g : ℤ) - 2 + 2 * (m : ℤ)

def IsSmoothLegendrianCurve (C : Set (ComplexProj 4)) (g d : ℕ) : Prop :=
  IsLegendrianCurve C ∧ HasCurveGenus C g ∧ HasCurveDegree C d

def HasMinSurfaceDegree (C : Set (ComplexProj 4)) (s : ℕ) : Prop :=
  1 ≤ s ∧
    (∃ F : MvPolynomial (Fin 4) ℂ, F ≠ 0 ∧ F.IsHomogeneous s ∧
      ∀ (v : Fin 4 → ℂ) (hv : v ≠ 0), projMk v hv ∈ C → MvPolynomial.eval v F = 0) ∧
    ∀ (k : ℕ), k < s → ∀ G : MvPolynomial (Fin 4) ℂ, G.IsHomogeneous k →
      (∀ (v : Fin 4 → ℂ) (hv : v ≠ 0), projMk v hv ∈ C → MvPolynomial.eval v G = 0) → G = 0

def castelnuovoBound (d : ℕ) : ℕ :=
  (d - 2) ^ 2 / 4

def legendrianGenusBound (d : ℕ) : ℕ :=
  ((Finset.Icc 3 (3 * d)).filter (fun s => Nat.choose (s + 2) 3 ≤ (s - 1) * d)).sup
    (fun s => (s - 2) * d / 2 + 1)

theorem legendrian_contact_surface_genus_bound {C : Set (ComplexProj 4)} {g d s : ℕ}
    (hC : IsSmoothLegendrianCurve C g d) (hs : HasMinSurfaceDegree C s) :
    2 * (g : ℤ) - 2 ≤ ((s : ℤ) - 2) * (d : ℤ) := by
  sorry

theorem legendrian_low_surface_genus_zero {C : Set (ComplexProj 4)} {g d s : ℕ}
    (hC : IsSmoothLegendrianCurve C g d) (hs : HasMinSurfaceDegree C s) (hle : s ≤ 2) :
    g = 0 := by
  sorry

theorem legendrian_planar_is_line {C : Set (ComplexProj 4)} {g d : ℕ}
    (hC : IsSmoothLegendrianCurve C g d) (hs : HasMinSurfaceDegree C 1) :
    d = 1 ∧ g = 0 := by
  sorry

theorem legendrian_subquadratic_genus_bound {C : Set (ComplexProj 4)} {g d : ℕ}
    (hC : IsSmoothLegendrianCurve C g d) :
    1 ≤ d ∧ g ≤ legendrianGenusBound d ∧ 4 * g ^ 2 < 6 * d ^ 3 := by
  sorry

theorem mathoverflow_506075_question2_false :
    ¬ ∃ α : ℝ, 0 < α ∧
      Set.Infinite {p : ℕ × ℕ | ∃ C : Set (ComplexProj 4),
        IsSmoothLegendrianCurve C p.1 p.2 ∧ α * (p.2 : ℝ) ^ 2 ≤ (p.1 : ℝ)} := by
  sorry

theorem mathoverflow_506075_question3 :
    (∀ (C : Set (ComplexProj 4)) (g d : ℕ),
      IsSmoothLegendrianCurve C g d → g ≤ legendrianGenusBound d) ∧
    (∀ d : ℕ, d = 4 ∨ d = 11 ∨ d = 13 ∨ 15 ≤ d →
      legendrianGenusBound d < castelnuovoBound d) ∧
    Filter.Tendsto (fun d : ℕ => (legendrianGenusBound d : ℝ) / (castelnuovoBound d : ℝ))
      Filter.atTop (nhds 0) := by
  sorry

theorem fermat_kummer_duality_legendrian_family :
    ∀ k : ℕ, ∃ C : Set (ComplexProj 4),
      IsSmoothLegendrianCurve C (9 * k * 4 ^ k / 2 + 1) (9 * 4 ^ k) := by
  sorry

theorem binary_line_kummer_duality_legendrian_family :
    ∀ t : ℕ, 1 ≤ t → ∃ (C : Set (ComplexProj 4)) (g : ℕ),
      IsSmoothLegendrianCurve C g (4 ^ t) ∧
      6 * ((g : ℤ) - 1) = (3 * (t : ℤ) - 5) * 4 ^ t - (-2 : ℤ) ^ t := by
  sorry

theorem legendrian_genus_over_degree_unbounded :
    ∀ M : ℝ, ∃ (C : Set (ComplexProj 4)) (g d : ℕ),
      IsSmoothLegendrianCurve C g d ∧ 0 < d ∧ M ≤ (g : ℝ) / (d : ℝ) := by
  sorry

theorem mathoverflow_506075_question1 :
    ∃ (C : Set (ComplexProj 4)) (g d : ℕ),
      IsSmoothLegendrianCurve C g d ∧ 0 < d ∧ (2 : ℝ) ≤ (g : ℝ) / (d : ℝ) := by
  sorry

end Mathoverflow506075

end
