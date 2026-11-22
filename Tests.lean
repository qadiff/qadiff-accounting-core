import AccountingCore

open AccountingCore

def cash : Key := ⟨"cash", "JPY"⟩
def capital : Key := ⟨"capital", "JPY"⟩
def sales : Key := ⟨"sales", "JPY"⟩
def sample : Input :=
  { units := [⟨"JPY", 0⟩], opening := [⟨cash, 100⟩, ⟨capital, -100⟩],
    entries := [⟨"sale-1", [⟨cash, 30⟩, ⟨sales, -30⟩]⟩] }

#guard (rowFor sample cash).closing == 130
#guard (rowFor sample cash).debit == 30
#guard (rowFor sample sales).credit == 30
#guard turnover [⟨cash, 20⟩, ⟨cash, -5⟩, ⟨cash, 0⟩, ⟨⟨"cash", "USD"⟩, 99⟩] cash == (20, 5)

private def sampleResult := calculate sample
#guard checkResult sample sampleResult
#guard !checkResult sample { sampleResult with rows := [] }
#guard !checkResult sample { sampleResult with rows := sampleResult.rows ++ sampleResult.rows }
#guard !checkResult sample { sampleResult with carryForward := [] }
#guard checkResult sample { rows := sampleResult.rows.reverse,
                            carryForward := sampleResult.carryForward.reverse }
#guard net (reversePostings [⟨cash, 30⟩, ⟨sales, -30⟩]) cash == -30
#guard unitTotal [⟨⟨"cash", "JPY"⟩, 10⟩, ⟨⟨"cash", "USD"⟩, -10⟩] "JPY" == 10

private def sampleReporting : Reporting :=
  { accounts := [⟨"cash", .cash⟩, ⟨"capital", .equity⟩, ⟨"sales", .revenue⟩],
    cashAllocations := [⟨"sale-1", 0, [⟨.operating, 30⟩]⟩] }

#guard match calculateStatements sample sampleReporting with
  | .ok { statements := [s] } =>
    s.profitAndLoss.netIncome == 30 &&
    s.balanceSheet.totalEquity == 130 &&
    s.balanceSheet.cashAndEquivalents == 130 &&
    s.cashFlow.closingCash == 130
  | _ => false

#guard (calculateStatements sample sampleReporting).toOption ==
  (statementsFromLedger sample sampleResult sampleReporting).toOption

#guard match calculateStatements { sample with entries := [⟨"sale-1", [⟨cash, 30⟩]⟩] } sampleReporting with
  | .error message => message == "UNBALANCED_ENTRY:sale-1:JPY"
  | .ok _ => false

def main : IO Unit := IO.println "Core examples and rejection cases passed."
