       01  VA-BENEFIT-AWARD.
           05  AWARD-RECORD-ID       PIC X(12).
           05  CLAIMANT-SSN-LAST4    PIC 9(4).
           05  EFFECTIVE-DATE        PIC 9(8).
           05  BENEFIT-AMOUNT        PIC S9(7)V99 USAGE COMP-3.
           05  ALTERNATE-VIEW        REDEFINES BENEFIT-AMOUNT PIC S9(9) USAGE COMP-3.
           05  WITHHOLDING-AMOUNT    PIC S9(5)V99 USAGE COMP-3.
           05  PAYMENT-COUNT         PIC 9(3).
           05  REMARK-TEXT           PIC X(20).
           05  PAYMENT-SCHEDULE.
               10  SCHEDULE-COUNT    PIC 9(2).
               10  SCHEDULE-ITEM OCCURS 2 TIMES.
                   15  SCHEDULE-DATE PIC 9(8).
                   15  SCHEDULE-AMOUNT PIC S9(5)V99 USAGE COMP-3.
